From Stdlib Require Import ZArith.
From Stdlib Require Import List.
Import ListNotations.

Require Import RocqProofs.CipherTheory.

Open Scope Z_scope.

(** * FeedbackCipher: the generic stateful / feedback stream cipher and its round-trip

    The reusable, cipher-agnostic core of the keystream axis (THEORY.md sec 6: feedforward ->
    feedback).  A FEEDBACK CIPHER carries a state [S].  At each symbol, a [shift : S -> Z] reads the
    shift off the state (it must depend on the state ALONE, so decryption -- which does not yet know
    the plaintext -- can compute the same shift), and a [next : S -> Z -> S] advances the state using
    the recovered / plaintext symbol (this is where feedback enters).  This one signature spans the
    whole feedforward -> feedback spectrum:

      - feedforward (fixed schedule) : [S = nat] (position); [shift i = sched i];
                                       [next i _ = S i] (ignores plaintext);
      - feedback (autokey)           : [S = list Z] (FIFO of pending shifts); [shift (k::_) = k];
                                       [next q m = tail q ++ [m]];
      - PRNG register (Gromark, ...)  : the schedule is a pure function of a primer -- an instance of
                                       the feedforward case.

    The single round-trip lemma below ([feedback_roundtrip_gen], and its shared-step corollary
    [feedback_roundtrip]) subsumes the fixed-schedule stream cipher, the Autokey cipher, and any
    lagged-Fibonacci PRNG keystream.

    ** Headline results.
    - [feedback_roundtrip_gen] : the one generic round-trip -- given enc's and dec's step agree on
                                 the shift and next-state for coupled states (an explicit
                                 state-coupling relation [R]), dec inverts enc on any all-residue msg.
    - [feedback_roundtrip]     : the shared-step corollary ([R := eq]), used by every instance.

    Everything here is parametric over the alphabet modulus [p] (via [CipherTheory.mshift] /
    [munshift] / [in_range]); the [ciphering] repo's [theory/Keystream.v] instantiates it at
    [p = 26] and derives the concrete senc / Autokey / Gromark instances.

    NOTE.  The Rimekey / Rimekey2 / Rimekey3 hand ciphers (ciphering's [theory/HandCipher.v],
    [theory/Rimekey2.v], [theory/RimekeyNL.v]) share exactly this feedback shape (a keystream
    register advanced by a recovered symbol) and could later be reinstantiated on this generic core;
    that refactor is intentionally left for a future pass. *)

Section Feedback.
  Variable p : Z.
  Context {S : Type}.
  Variable eshift : S -> Z.
  Variable enext  : S -> Z -> S.
  Variable dshift : S -> Z.
  Variable dnext  : S -> Z -> S.

  Fixpoint fenc (s : S) (msg : list Z) : list Z :=
    match msg with
    | [] => []
    | m :: ms => mshift p (eshift s) m :: fenc (enext s m) ms
    end.

  Fixpoint fdec (s : S) (ct : list Z) : list Z :=
    match ct with
    | [] => []
    | c :: cr =>
        let m := munshift p (dshift s) c in
        m :: fdec (dnext s m) cr
    end.
End Feedback.

(** ** The one generic round-trip

    Enc and dec need not use the same state VALUES; they only need to stay COUPLED by a relation [R]
    such that coupled states (i) agree on the shift and (ii) stay coupled after each advances on the
    recovered plaintext symbol.  These are exactly the honest hypotheses. *)
Section FeedbackRT.
  Variable p : Z.
  Context {S : Type}.
  Variable eshift : S -> Z.
  Variable enext  : S -> Z -> S.
  Variable dshift : S -> Z.
  Variable dnext  : S -> Z -> S.
  Variable R : S -> S -> Prop.
  Hypothesis Hshift : forall se sd, R se sd -> eshift se = dshift sd.
  Hypothesis Hnext  : forall se sd m, R se sd -> R (enext se m) (dnext sd m).

  Lemma feedback_roundtrip_gen :
    forall msg se sd,
      R se sd ->
      Forall (in_range p) msg ->
      fdec p dshift dnext sd (fenc p eshift enext se msg) = msg.
  Proof.
    induction msg as [| m ms IH]; intros se sd HR Htext.
    - reflexivity.
    - inversion Htext as [| ? ? Hm Hrest]; subst.
      simpl.
      rewrite (Hshift se sd HR).
      rewrite mshift_correct by exact Hm.
      rewrite (IH (enext se m) (dnext sd m)).
      + reflexivity.
      + apply Hnext. exact HR.
      + exact Hrest.
  Qed.
End FeedbackRT.

(** The shared-step corollary: when enc and dec use the SAME shift/next and the SAME start state,
    the coupling relation is equality and both hypotheses hold trivially.  This is the workhorse the
    concrete instances (fixed schedule, Autokey, Gromark) all reduce to. *)
Theorem feedback_roundtrip :
  forall (p : Z) {S : Type} (shiftf : S -> Z) (nextf : S -> Z -> S) (s0 : S) (msg : list Z),
    Forall (in_range p) msg ->
    fdec p shiftf nextf s0 (fenc p shiftf nextf s0 msg) = msg.
Proof.
  intros p S shiftf nextf s0 msg Htext.
  apply (feedback_roundtrip_gen p shiftf nextf shiftf nextf eq).
  - intros se sd Hr. subst. reflexivity.
  - intros se sd m Hr. subst. reflexivity.
  - reflexivity.
  - exact Htext.
Qed.

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* NB: no [Set Default Proof Using] here.  Unlike the arithmetic files (whose sections range only
   over type variables, so "Type" suffices), this file's sections carry algebraic *hypotheses*
   ([p_pos], the group laws) that individual lemmas use *selectively*.  A blanket "All" would
   attach every hypothesis (e.g. [0 < p]) to every lemma, so a downstream [rewrite mshift_hom]
   would spawn a spurious [0 < p] side goal.  Letting the kernel infer each proof's real
   dependencies keeps every lemma's signature minimal and composable. *)

(** * CipherTheory: Reusable Foundations for Symmetric Ciphers

    The generalizable algebra underneath classical symmetric ciphers, in three layers:

    - [AbstractCipher]  — a keyed pair (encrypt, decrypt) is a cipher when decrypt is a
      left inverse of encrypt.  Correctness alone forces encryption to be injective.
    - [AbelianTranslation] — over any abelian group, "translate the message by the key"
      is a correct cipher whose key map is a group homomorphism into the permutations of
      the message space.  This is the structure Caesar / Vigenere / one-time-pad share.
    - [ModularShift] and [StreamShiftCipher] — the concrete instance over Z/pZ: a single
      symbol shift, and a list cipher driven by a per-position *key schedule* [nat -> Z].
      A constant schedule is Caesar; a periodic schedule is Vigenere; a full-length,
      used-once schedule is the one-time pad.  All three are one definition, one proof.

    Domain projects (e.g. the [ciphering] repo's [Vigenere.v]) instantiate the schedule and
    inherit round-trip correctness, the Caesar specialization, key composition, and the
    one-time-pad key-uniqueness that underlies Shannon perfect secrecy.

    Cross-confirmed numerically by the PARI/GP witnesses in ciphering/cas/. *)

(** ** Layer 1: Abstract cipher — correctness is a left inverse, and forces injectivity *)

Section AbstractCipher.
  Context {K M : Type}.
  Variable enc : K -> M -> M.
  Variable dec : K -> M -> M.

  (** A cipher is *correct* when decrypting under a key undoes encrypting under it. *)
  Definition cipher_correct : Prop := forall (k : K) (m : M), dec k (enc k m) = m.

  (** Correctness alone makes encryption injective in the message, for every fixed key —
      the reason decryption is well defined: no two plaintexts share a ciphertext. *)
  Theorem cipher_enc_injective :
    cipher_correct ->
    forall (k : K) (m1 m2 : M), enc k m1 = enc k m2 -> m1 = m2.
  Proof.
    intros Hcorrect k m1 m2 Henc.
    rewrite <- (Hcorrect k m1), <- (Hcorrect k m2), Henc. reflexivity.
  Qed.
End AbstractCipher.

(** ** Layer 2: Translation over an abelian group — the shared structure of shift ciphers *)

Section AbelianTranslation.
  Context {G : Type}.
  Variable add : G -> G -> G.
  Variable neg : G -> G.
  Variable zero : G.

  Hypothesis add_assoc : forall a b c, add a (add b c) = add (add a b) c.
  Hypothesis add_comm  : forall a b, add a b = add b a.
  Hypothesis add_zero  : forall a, add a zero = a.
  Hypothesis add_neg   : forall a, add a (neg a) = zero.

  (** Message space = key space = the group.  Encrypt = translate by the key. *)
  Definition tenc (k m : G) : G := add m k.
  Definition tdec (k c : G) : G := add c (neg k).

  (** Round-trip correctness, purely from the group axioms. *)
  Theorem translation_correct : forall k m, tdec k (tenc k m) = m.
  Proof.
    intros k m. unfold tdec, tenc.
    rewrite <- add_assoc, add_neg, add_zero. reflexivity.
  Qed.

  (** The identity key is the group identity: [E_0 = id]. *)
  Theorem translation_id : forall m, tenc zero m = m.
  Proof. intro m. unfold tenc. apply add_zero. Qed.

  (** Decryption under [k] is encryption under the inverse key: [D_k = E_{-k}]. *)
  Theorem translation_dec_is_enc_neg : forall k c, tdec k c = tenc (neg k) c.
  Proof. intros k c. reflexivity. Qed.

  (** The key map is a group homomorphism into the permutations of the message space:
      encrypting under [k1] then [k2] equals encrypting once under [k1 + k2]. *)
  Theorem translation_hom :
    forall k1 k2 m, tenc k2 (tenc k1 m) = tenc (add k1 k2) m.
  Proof. intros k1 k2 m. unfold tenc. rewrite add_assoc. reflexivity. Qed.

  (** Consequently the cipher operations commute — the group of ciphers is abelian. *)
  Theorem translation_comm :
    forall k1 k2 m, tenc k2 (tenc k1 m) = tenc k1 (tenc k2 m).
  Proof.
    intros k1 k2 m. rewrite !translation_hom. unfold tenc.
    f_equal. apply add_comm.
  Qed.

  (** One-time-pad key uniqueness (the crux of perfect secrecy): for a fixed plaintext [m]
      and *any* target ciphertext [c], the key [c - m] takes [m] to [c] — and it is the only
      one.  Hence every ciphertext is reachable from every plaintext under exactly one key. *)
  Theorem translation_key_exists : forall m c, tenc (add c (neg m)) m = c.
  Proof.
    intros m c. unfold tenc.
    rewrite add_assoc, (add_comm m c), <- add_assoc, add_neg.
    apply add_zero.
  Qed.

  Theorem translation_key_unique : forall m c k, tenc k m = c -> k = add c (neg m).
  Proof.
    intros m c k Henc. unfold tenc in Henc.
    rewrite <- Henc, (add_comm m k), <- add_assoc, add_neg, add_zero. reflexivity.
  Qed.
End AbelianTranslation.

(** ** Layer 3a: The concrete symbol shift over Z/pZ *)

Definition in_range (p x : Z) : Prop := 0 <= x < p.

Section ModularShift.
  Variable p : Z.
  Hypothesis p_pos : 0 < p.

  (** Shift a residue by [k], reduced mod [p]; and its inverse. *)
  Definition mshift   (k x : Z) : Z := (x + k) mod p.
  Definition munshift (k c : Z) : Z := (c - k) mod p.

  (** Encryption output is always a valid residue. *)
  Lemma mshift_in_range : forall k x, in_range p (mshift k x).
  Proof. intros k x. unfold in_range, mshift. apply Z.mod_pos_bound. exact p_pos. Qed.

  (** Round-trip on a residue: [munshift k (mshift k x) = x]. *)
  Theorem mshift_correct : forall k x, in_range p x -> munshift k (mshift k x) = x.
  Proof.
    intros k x Hx. unfold munshift, mshift.
    rewrite Zminus_mod_idemp_l.
    replace (x + k - k) with x by ring.
    apply Z.mod_small. exact Hx.
  Qed.

  (** Injectivity in the message for a fixed key — the concrete face of [cipher_enc_injective]. *)
  Theorem mshift_injective :
    forall k x1 x2, in_range p x1 -> in_range p x2 -> mshift k x1 = mshift k x2 -> x1 = x2.
  Proof.
    intros k x1 x2 H1 H2 Heq.
    rewrite <- (mshift_correct k x1 H1), <- (mshift_correct k x2 H2), Heq. reflexivity.
  Qed.

  (** The zero key is the identity on residues: [E_0 = id]. *)
  Theorem mshift_id : forall x, in_range p x -> mshift 0 x = x.
  Proof.
    intros x Hx. unfold mshift. rewrite Z.add_0_r. apply Z.mod_small. exact Hx.
  Qed.

  (** Key composition / homomorphism: [E_k2 . E_k1 = E_{k1+k2}] (keys added mod p). *)
  Theorem mshift_hom :
    forall k1 k2 x, mshift k2 (mshift k1 x) = mshift ((k1 + k2) mod p) x.
  Proof.
    intros k1 k2 x. unfold mshift.
    rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
    f_equal. ring.
  Qed.

  (** Decryption is encryption under the mod-inverse key: [D_k = E_{(-k) mod p}]. *)
  Theorem mshift_dec_is_enc_neg :
    forall k c, munshift k c = mshift ((- k) mod p) c.
  Proof.
    intros k c. unfold munshift, mshift.
    rewrite Zplus_mod_idemp_r. f_equal.
  Qed.

  (** One-time-pad key uniqueness at the symbol level. *)
  Theorem mshift_key_exists :
    forall x c, in_range p c -> mshift ((c - x) mod p) x = c.
  Proof.
    intros x c Hc. unfold mshift.
    rewrite Zplus_mod_idemp_r.
    replace (x + (c - x)) with c by ring.
    apply Z.mod_small. exact Hc.
  Qed.

  Theorem mshift_key_unique :
    forall x c k, mshift k x = c -> (k mod p) = ((c - x) mod p).
  Proof.
    intros x c k Henc. unfold mshift in Henc.
    rewrite <- Henc.
    rewrite Zminus_mod_idemp_l.
    replace (x + k - x) with k by ring.
    reflexivity.
  Qed.
End ModularShift.

(** ** Layer 3b: The list cipher driven by a key schedule — Caesar, Vigenere, and OTP in one *)

(** [mapi_from f i l] applies [f] to each element together with its position, starting at [i].
    A map that can see the index is exactly what a per-position key schedule needs. *)
Fixpoint mapi_from {A B : Type} (f : nat -> A -> B) (i : nat) (l : list A) : list B :=
  match l with
  | []      => []
  | x :: xs => f i x :: mapi_from f (S i) xs
  end.

Definition mapi {A B : Type} (f : nat -> A -> B) (l : list A) : list B := mapi_from f 0 l.

(** An index-aware map preserves length (a cipher never adds or drops symbols). *)
Lemma mapi_from_length :
  forall {A B : Type} (f : nat -> A -> B) (l : list A) (i : nat),
    length (mapi_from f i l) = length l.
Proof.
  intros A B f l. induction l as [| x xs IH]; intro i; simpl; [ reflexivity | rewrite IH; reflexivity ].
Qed.

Lemma mapi_length :
  forall {A B : Type} (f : nat -> A -> B) (l : list A), length (mapi f l) = length l.
Proof. intros A B f l. apply mapi_from_length. Qed.

(** Position-indexed maps with a pointwise inverse cancel: if [g j] undoes [f j] on every element
    satisfying [P], then gathering with [g] after [f] is the identity on any all-[P] list.  This is
    the shared engine of round-trip correctness for symbol-wise ciphers — the stream cipher's
    [stream_roundtrip] (P := in_range p, f/g := shift/unshift) and any reciprocal/involution cipher
    (Beaufort: f = g = the self-inverse step) are both instances. *)
Lemma mapi_from_pointwise_inverse :
  forall {A B : Type} (P : A -> Prop) (f : nat -> A -> B) (g : nat -> B -> A) (l : list A) (i : nat),
    (forall j x, P x -> g j (f j x) = x) ->
    Forall P l ->
    mapi_from g i (mapi_from f i l) = l.
Proof.
  intros A B P f g l. induction l as [| x xs IH]; intros i Hfg Hall.
  - reflexivity.
  - simpl. inversion Hall as [| ? ? Hx Hrest]; subst.
    rewrite Hfg by exact Hx.
    rewrite (IH (S i) Hfg Hrest). reflexivity.
Qed.

(** Pointwise-equal index functions produce equal maps — the engine behind schedule
    extensionality below (two schedules that agree at every position encrypt identically). *)
Lemma mapi_from_ext :
  forall {A B : Type} (f g : nat -> A -> B) (l : list A) (i : nat),
    (forall j x, f j x = g j x) -> mapi_from f i l = mapi_from g i l.
Proof.
  intros A B f g l. induction l as [| x xs IH]; intros i Hfg.
  - reflexivity.
  - simpl. rewrite Hfg, IH by exact Hfg. reflexivity.
Qed.

Section StreamShiftCipher.
  Variable p : Z.
  Hypothesis p_pos : 0 < p.

  (** A *schedule* assigns a shift to each position.  The cipher shifts symbol [i] by
      [sched i].  Instantiating [sched] gives the classical ciphers (see [Vigenere.v]). *)
  Definition senc (sched : nat -> Z) (m : list Z) : list Z :=
    mapi (fun i x => mshift p (sched i) x) m.
  Definition sdec (sched : nat -> Z) (c : list Z) : list Z :=
    mapi (fun i x => munshift p (sched i) x) c.

  (** Encryption/decryption preserve length — needed to align a regenerated keystream with the
      ciphertext (e.g. Gromark's deterministic keystream). *)
  Lemma senc_length : forall sched m, length (senc sched m) = length m.
  Proof. intros sched m. apply mapi_length. Qed.
  Lemma sdec_length : forall sched c, length (sdec sched c) = length c.
  Proof. intros sched c. apply mapi_length. Qed.

  (** Round-trip correctness for any schedule, on any all-residue message.  Proved with the
      offset generalized so the two index-aligned traversals stay in lockstep. *)
  Lemma stream_roundtrip_from :
    forall sched m i,
      Forall (in_range p) m ->
      mapi_from (fun j x => munshift p (sched j) x) i
                (mapi_from (fun j x => mshift p (sched j) x) i m) = m.
  Proof.
    intros sched m. induction m as [| x xs IH]; intros i Hall.
    - reflexivity.
    - simpl. inversion Hall as [| ? ? Hx Hrest]; subst.
      rewrite mshift_correct by (exact p_pos || exact Hx).
      rewrite IH by exact Hrest. reflexivity.
  Qed.

  Theorem stream_roundtrip :
    forall sched m, Forall (in_range p) m -> sdec sched (senc sched m) = m.
  Proof.
    intros sched m Hall. unfold sdec, senc, mapi.
    apply stream_roundtrip_from. exact Hall.
  Qed.

  (** A schedule that ignores the position collapses to a uniform shift — a plain [List.map].
      This is what makes Caesar the constant-schedule special case of the stream cipher. *)
  Lemma mapi_from_const :
    forall {A B : Type} (g : A -> B) (l : list A) i,
      mapi_from (fun _ x => g x) i l = List.map g l.
  Proof.
    intros A B g l. induction l as [| x xs IH]; intro i.
    - reflexivity.
    - simpl. rewrite IH. reflexivity.
  Qed.

  Theorem senc_const_is_uniform_shift :
    forall s m, senc (fun _ => s) m = List.map (mshift p s) m.
  Proof. intros s m. unfold senc, mapi. apply mapi_from_const. Qed.

  (** Schedule extensionality: [senc] sees a schedule only through its values, so two schedules
      that agree at every position are interchangeable.  This is how a domain cipher rewrites its
      concrete schedule (a period-1 key to a constant, a summed key to a pointwise sum). *)
  Lemma senc_ext :
    forall s1 s2 m, (forall i, s1 i = s2 i) -> senc s1 m = senc s2 m.
  Proof.
    intros s1 s2 m Hs. unfold senc, mapi.
    apply mapi_from_ext. intros j x. rewrite Hs. reflexivity.
  Qed.

  (** Key composition at the list level: encrypting under schedule [s1] then [s2] equals
      encrypting once under the pointwise-summed schedule.  The homomorphism, lifted to lists. *)
  Lemma senc_hom_from :
    forall s1 s2 m i,
      mapi_from (fun j x => mshift p (s2 j) x) i (mapi_from (fun j x => mshift p (s1 j) x) i m)
      = mapi_from (fun j x => mshift p ((s1 j + s2 j) mod p) x) i m.
  Proof.
    intros s1 s2 m. induction m as [| x xs IH]; intro i.
    - reflexivity.
    - simpl. rewrite mshift_hom. rewrite IH. reflexivity.
  Qed.

  Theorem senc_hom :
    forall s1 s2 m,
      senc s2 (senc s1 m) = senc (fun i => (s1 i + s2 i) mod p) m.
  Proof. intros s1 s2 m. unfold senc, mapi. apply senc_hom_from. Qed.
End StreamShiftCipher.

(** ** Layer 4: The substitution-permutation network — iterated rounds

    An SP-network is a keyed cipher built by ITERATING a round that alternates confusion
    (substitution) with diffusion (permutation).  Nicodemus (the ciphering repo) is the two-layer,
    one-round case; a strong cipher iterates.  This is the reusable correctness skeleton, generic
    over the block type [M] and a *validity predicate* [P] (e.g. "a length-n list of residues"):
    if every round is invertible ON and PRESERVES [P], then the R-round cipher is invertible —
    proven ONCE by induction on the round count.  A concrete design instantiates [P], the per-round
    encrypt/decrypt families [rf]/[rg] (each a key-add ∘ S-box ∘ mix and its inverse), and inherits
    round-trip correctness for free at any depth.  This is the payoff of having the theory before
    the construction: correctness of an arbitrary-depth cipher is one induction, not one proof per
    round.  See the ciphering repo's novel cipher for the instantiation. *)

Section SPNetwork.
  Context {M : Type}.
  Variable P : M -> Prop.                 (** block validity, preserved by every round *)

  Definition round_inverts (f g : M -> M) : Prop := forall m, P m -> g (f m) = m.
  Definition round_preserves (f : M -> M) : Prop := forall m, P m -> P (f m).

  Variable rf : nat -> M -> M.            (** round i's encryption layer *)
  Variable rg : nat -> M -> M.            (** round i's decryption layer *)
  Hypothesis rounds_invert   : forall i, round_inverts (rf i) (rg i).
  Hypothesis rounds_preserve : forall i, round_preserves (rf i).

  (** Encrypt applies rounds 0,1,…,R-1 in order; decrypt undoes R-1,…,1,0. *)
  Fixpoint spn_enc (R : nat) (m : M) : M :=
    match R with O => m | S k => rf k (spn_enc k m) end.
  Fixpoint spn_dec (R : nat) (c : M) : M :=
    match R with O => c | S k => spn_dec k (rg k c) end.

  (** Validity is preserved through the whole network (needed to feed each round's inverse). *)
  Lemma spn_enc_preserves : forall R m, P m -> P (spn_enc R m).
  Proof.
    induction R as [| k IH]; intros m Hm; simpl.
    - exact Hm.
    - apply (rounds_preserve k). apply IH. exact Hm.
  Qed.

  (** Round-trip correctness at ANY depth — one induction on the round count. *)
  Theorem spn_roundtrip : forall R m, P m -> spn_dec R (spn_enc R m) = m.
  Proof.
    induction R as [| k IH]; intros m Hm; simpl.
    - reflexivity.
    - rewrite (rounds_invert k (spn_enc k m)) by (apply spn_enc_preserves; exact Hm).
      apply IH. exact Hm.
  Qed.
End SPNetwork.

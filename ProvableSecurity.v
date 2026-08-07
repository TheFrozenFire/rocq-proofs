From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(** * ProvableSecurity: a constructive, finite-sample game-based security model

    This is the cipher-agnostic bridge from the classical hand-cipher ladder to the MODERN
    provable-security canon: game-based definitions of a distinguisher, PRF advantage, and an
    IND-style distinguishing advantage, together with the REDUCTION skeleton those definitions
    exist to support ("if the keyed primitive is a PRF then the construction is secure, with an
    explicit advantage relation").  A domain file (see [Ciphering.theory.RimekeyPRF]) instantiates
    the primitive and the construction and inherits a concrete-security bound.

    ** How "probability / advantage" is modeled (HONEST closure — read this first)

    We stay 0-axiom and fully constructive by modeling probability COMBINATORIALLY as a COUNT over
    an explicit FINITE sample space, exactly the integer-fraction discipline of
    [Glacis2Bound.trail_num / trail_den] (CLAUDE.md #3: integers, never a real-number stand-in).

      - A sample space is an explicit [list] of keys (the "keyspace sample").  For a uniform
        keyspace this is the enumeration of all keys; nothing forces it to be exhaustive, so the
        model also covers a sampled / query-bounded adversary.
      - An EVENT is a boolean predicate; its PROBABILITY is [count / length sample] — we carry the
        pair (numerator = number of keys on which the event holds, denominator = sample size) and
        compare advantages by the numerator over a COMMON denominator, never dividing.
      - A distinguisher's ADVANTAGE in a two-world game is [|#wins in world 0 - #wins in world 1|]
        over the common sample — an integer count difference, the numerator of |Pr_0 - Pr_1|.

    This captures: the SHAPE of the PRF / IND games (two worlds, a boolean distinguisher, advantage
    = gap between the two worlds), the concrete-security IDIOM (explicit advantage as a bounded
    quantity, no asymptotics / no negligible-function limits), and — the load-bearing part — the
    REDUCTION as a CONSTRUCTIVE function turning a construction-distinguisher into a primitive-
    distinguisher with [Adv_construction <= Adv_primitive] provable by rewriting, because the two
    games become LITERALLY the same count.

    What it does NOT capture: it is not a measure-theoretic [Pr] over a probability space with
    independent coin tosses; there is no computational / running-time bound on the adversary (it is
    an arbitrary Rocq function — so this is INFORMATION-THEORETIC indistinguishability of the two
    world-transcripts under the counting measure, the honest reading); and "the primitive is a PRF"
    is a HYPOTHESIS (a numeric bound on [prf_adv]) that this development does not itself discharge
    for any concrete keyed alphabet — establishing it is exactly the modern-cryptographic step a
    hand cipher cannot take.  See [RimekeyPRF]'s caveats for what that means for Rimekey.

    ** Correspondence to EasyCrypt / SSProve (comment only — not imported)

    EasyCrypt's [PRF] / [Ind] game modules phrase advantage as [|Pr[Game_real] - Pr[Game_ideal]|]
    with the reduction written as an adversary module [B(A)] that calls [A] and answers its oracle
    with the challenge oracle; the proof is a sequence of game hops each justified by a [byequiv]
    or a bounded loss.  SSProve does the same in a package/rule algebra where the reduction is a
    composition of packages and the advantage is the sum of per-hop bounds (the triangle
    inequality).  Our [reduction_advantage_le] is the finite-count shadow of exactly that one-hop
    "compose the distinguisher with the world-transform" step: [world_transform] is EasyCrypt's
    reduction module [B], and [reduction_preserves_worlds] is the [byequiv] that its two worlds
    coincide with the primitive's two worlds.  The advantage inequality is then [<=] with equality
    in the clean single-hop case, and [<= adv + slack] once real hops accumulate loss. *)

(** ** 1. Sample spaces, events, counts

    A world/experiment over a key type [K] is a boolean-valued outcome per key (the distinguisher's
    guess after interacting with that world under that key).  We count, over an explicit finite key
    sample, the keys on which the guess is [true] ("distinguisher outputs 1"). *)

Section Counting.
  Context {K : Type}.

  (** Number of keys in [sample] on which the boolean event [e] holds — the numerator of a
      probability whose denominator is [length sample]. *)
  Fixpoint count (e : K -> bool) (sample : list K) : nat :=
    match sample with
    | [] => O
    | k :: ks => (if e k then 1 else 0) + count e ks
    end.

  Lemma count_le_length : forall e sample, (count e sample <= length sample)%nat.
  Proof.
    intros e sample. induction sample as [| k ks IH]; simpl; [ lia | ].
    destruct (e k); lia.
  Qed.

  (** Two events that agree on every key of the sample have equal counts — the engine of every
      reduction step (the reduced game and the primitive game agree key-by-key). *)
  Lemma count_ext :
    forall (e e' : K -> bool) sample,
      (forall k, In k sample -> e k = e' k) -> count e sample = count e' sample.
  Proof.
    intros e e' sample. induction sample as [| k ks IH]; intro Hagree; simpl; [ reflexivity | ].
    rewrite (Hagree k (or_introl eq_refl)).
    rewrite IH by (intros k' Hk'; apply Hagree; right; exact Hk'). reflexivity.
  Qed.
End Counting.

(** ** 2. The distinguishing advantage between two worlds

    [Zcount] is the integer count (the probability numerator).  The ADVANTAGE of a distinguisher
    between world [w0] and world [w1] over a common [sample] is [|Zcount w0 - Zcount w1|]: the
    numerator of [|Pr[D=1 | world0] - Pr[D=1 | world1]|].  Because the denominator (sample size) is
    shared, comparing advantages is comparing these integer numerators — exactly the cross-
    multiplication discipline of [Glacis2Bound]. *)

Definition Zcount {K : Type} (e : K -> bool) (sample : list K) : Z :=
  Z.of_nat (count e sample).

(** The distinguishing advantage as an integer numerator over the common sample. *)
Definition dist_adv {K : Type} (w0 w1 : K -> bool) (sample : list K) : Z :=
  Z.abs (Zcount w0 sample - Zcount w1 sample).

Lemma dist_adv_nonneg :
  forall {K} (w0 w1 : K -> bool) (sample : list K), 0 <= dist_adv w0 w1 sample.
Proof. intros K w0 w1 sample. apply Z.abs_nonneg. Qed.

(** Advantage is symmetric in the two worlds (swapping "real" and "ideal" negates the gap, whose
    absolute value is unchanged). *)
Lemma dist_adv_sym :
  forall {K} (w0 w1 : K -> bool) (sample : list K),
    dist_adv w0 w1 sample = dist_adv w1 w0 sample.
Proof.
  intros K w0 w1 sample. unfold dist_adv. rewrite <- Z.abs_opp. f_equal. ring.
Qed.

(** Advantage is bounded by the sample size (a probability numerator is at most the denominator):
    [Adv <= |sample|], i.e. [Pr-gap <= 1].  The honest "advantage is a probability" sanity bound. *)
Lemma dist_adv_le_length :
  forall {K} (w0 w1 : K -> bool) (sample : list K),
    dist_adv w0 w1 sample <= Z.of_nat (length sample).
Proof.
  intros K w0 w1 sample. unfold dist_adv, Zcount.
  pose proof (count_le_length w0 sample) as H0.
  pose proof (count_le_length w1 sample) as H1.
  apply Z.abs_le. lia.
Qed.

(** If the two worlds' outcomes AGREE on every key of the sample, the advantage is exactly 0 — a
    distinguisher that cannot tell the worlds apart has no advantage (the perfect-indistinguisha-
    bility base case; also the terminal game hop of a reduction). *)
Theorem dist_adv_zero_of_agree :
  forall {K} (w0 w1 : K -> bool) (sample : list K),
    (forall k, In k sample -> w0 k = w1 k) -> dist_adv w0 w1 sample = 0.
Proof.
  intros K w0 w1 sample Hagree. unfold dist_adv, Zcount.
  rewrite (count_ext w0 w1 sample Hagree). rewrite Z.sub_diag. reflexivity.
Qed.

(** The triangle inequality across an intermediate ("hybrid") world — the arithmetic backbone of
    every game-hopping proof: the gap from world 0 to world 2 is at most the sum of the two
    consecutive gaps.  A multi-hop reduction sums its per-hop advantages by iterating this. *)
Theorem dist_adv_triangle :
  forall {K} (w0 w1 w2 : K -> bool) (sample : list K),
    dist_adv w0 w2 sample <= dist_adv w0 w1 sample + dist_adv w1 w2 sample.
Proof.
  intros K w0 w1 w2 sample. unfold dist_adv.
  pose proof (Z.abs_triangle (Zcount w0 sample - Zcount w1 sample)
                             (Zcount w1 sample - Zcount w2 sample)) as Htri.
  replace (Zcount w0 sample - Zcount w1 sample + (Zcount w1 sample - Zcount w2 sample))
    with (Zcount w0 sample - Zcount w2 sample) in Htri by ring.
  exact Htri.
Qed.

(** ** 3. The PRF game

    A PRF game pits a keyed function family [Fkey : key -> input -> output] against an IDEAL random
    function [rand : input -> output].  A PRF-distinguisher [D : (input -> output) -> bool] is given
    oracle access to a function and outputs a guess.

    - REAL world (under key [k]): [D] sees [Fkey k]  — the keyed family.
    - IDEAL world:                [D] sees [rand]     — a fixed random function.

    The PRF advantage is the distinguishing advantage between "[D] on the keyed family (per key)"
    and "[D] on the random function", over the key sample.  In the ideal world the outcome does not
    depend on [k], so its count is [length sample] copies of one boolean.  (A more refined model
    would resample [rand] per key; carrying a single ideal function keeps the reduction a clean
    one-hop and matches EasyCrypt's [RF] oracle being fixed within a game.) *)

Section PRFGame.
  Context {key input output : Type}.

  Variable Fkey : key -> (input -> output).   (** the keyed family under test *)
  Variable rand : input -> output.            (** the ideal random function (the challenge) *)

  (** The real-world outcome of a PRF-distinguisher [D] under key [k]. *)
  Definition prf_real (D : (input -> output) -> bool) (k : key) : bool := D (Fkey k).

  (** The ideal-world outcome (independent of [k]). *)
  Definition prf_ideal (D : (input -> output) -> bool) (k : key) : bool := D rand.

  (** PRF advantage of [D] over a key sample: |Pr[D on keyed] - Pr[D on random]| (numerator). *)
  Definition prf_adv (D : (input -> output) -> bool) (sample : list key) : Z :=
    dist_adv (prf_real D) (prf_ideal D) sample.

  Lemma prf_adv_nonneg : forall D sample, 0 <= prf_adv D sample.
  Proof. intros D sample. apply dist_adv_nonneg. Qed.

  Lemma prf_adv_le_length :
    forall D sample, prf_adv D sample <= Z.of_nat (length sample).
  Proof. intros D sample. apply dist_adv_le_length. Qed.
End PRFGame.

(** ** 4. The reduction skeleton — the payoff

    Setup mirroring EasyCrypt's [B(A)].  A CONSTRUCTION turns a function-oracle into a transcript
    the construction-distinguisher [A] examines.  Concretely:

      - [world_transform : (input -> output) -> transcript] builds, from an oracle, the object [A]
        sees (e.g. an encryption of a chosen message using the oracle as the keyed feedback).
      - [A : transcript -> bool] is the construction-distinguisher (the stream-cipher adversary).

    The REDUCED PRF-distinguisher is [B(A) := fun oracle => A (world_transform oracle)] — a concrete
    function ([reduction_dist] below), so everything stays computational and 0-axiom.

    The key structural fact ([reduction_preserves_worlds], EasyCrypt's [byequiv]): the reduced
    distinguisher's PRF-real / PRF-ideal worlds are, key-by-key, EXACTLY the construction's
    real / ideal worlds.  Then the two advantages are EQUAL ([reduction_advantage_eq]), giving the
    concrete-security bound [Adv_construction <= Adv_PRF] ([reduction_advantage_le]).  The [<=]
    (rather than [=]) is what a domain file states, because after the single ideal-world hop it will
    add its own (here zero, in general small) slack term. *)

Section Reduction.
  Context {key input output transcript : Type}.

  Variable Fkey : key -> (input -> output).
  Variable rand : input -> output.

  (** The construction's world-transform (uses an oracle to build the adversary's view). *)
  Variable world_transform : (input -> output) -> transcript.

  (** The construction-distinguisher. *)
  Variable A : transcript -> bool.

  (** The reduced PRF-distinguisher [B(A)]: run the construction on the oracle, then run [A]. *)
  Definition reduction_dist : (input -> output) -> bool :=
    fun oracle => A (world_transform oracle).

  (** The construction's REAL world under key [k]: [A] on the transcript built from the keyed
      family — this is what "the real stream cipher under key [k]" looks like to [A]. *)
  Definition constr_real (k : key) : bool := A (world_transform (Fkey k)).

  (** The construction's IDEAL world: [A] on the transcript built from the random function. *)
  Definition constr_ideal (k : key) : bool := A (world_transform rand).

  (** The construction advantage: distinguishing the real construction from the ideal one. *)
  Definition constr_adv (sample : list key) : Z :=
    dist_adv constr_real constr_ideal sample.

  (** EasyCrypt's [byequiv]: the reduced distinguisher's two PRF worlds ARE, definitionally, the
      construction's two worlds.  No hypothesis needed — [reduction_dist] was built to make this
      hold on the nose. *)
  Lemma reduction_preserves_worlds :
    (forall k, prf_real Fkey reduction_dist k = constr_real k)
    /\ (forall k, prf_ideal rand reduction_dist k = constr_ideal k).
  Proof.
    split; intro k; reflexivity.
  Qed.

  (** Therefore the construction advantage EQUALS the PRF advantage of the reduced distinguisher,
      on every sample.  This is the exact one-hop reduction. *)
  Theorem reduction_advantage_eq :
    forall sample, constr_adv sample = prf_adv Fkey rand reduction_dist sample.
  Proof.
    intro sample. unfold constr_adv, prf_adv. reflexivity.
  Qed.

  (** The concrete-security statement in the canonical direction: the construction's distinguishing
      advantage is at most the PRF advantage of the (explicit, constructed) reduced distinguisher.
      "If [Fkey] is a [(q, eps)]-PRF (every PRF-distinguisher making [q] queries has advantage
      [<= eps]), then the construction has advantage [<= eps]."  Here [<=] holds with equality; a
      domain instantiation weakens it to [<=] to absorb its own hop slack. *)
  Theorem reduction_advantage_le :
    forall sample, constr_adv sample <= prf_adv Fkey rand reduction_dist sample.
  Proof.
    intro sample. rewrite reduction_advantage_eq. apply Z.le_refl.
  Qed.

  (** The concrete-security COROLLARY: a numeric PRF bound [eps] transfers verbatim to the
      construction.  This is the statement a security claim cites: "secure up to advantage [eps]
      assuming [Fkey] is [eps]-PRF-secure against the reduced distinguisher." *)
  Theorem reduction_secure_of_prf_bound :
    forall sample eps,
      prf_adv Fkey rand reduction_dist sample <= eps ->
      constr_adv sample <= eps.
  Proof.
    intros sample eps Hbound.
    apply Z.le_trans with (m := prf_adv Fkey rand reduction_dist sample).
    - apply reduction_advantage_le.
    - exact Hbound.
  Qed.
End Reduction.

(** ** 5. IND-style distinguishing advantage (message indistinguishability)

    The IND game gives the adversary a challenge that is either an encryption of message [m0] or of
    message [m1] and asks it to tell which.  We phrase it directly as a distinguishing advantage
    between the two challenge worlds, over a key sample.  [enc : key -> msg -> ct] is the cipher;
    the adversary [A : ct -> bool] guesses.  When [enc _ m0] and [enc _ m1] are indistinguishable
    the advantage is 0 (perfect secrecy is the [dist_adv = 0] extreme, connecting to
    [Secrecy.perfectly_secret]). *)

Section INDGame.
  Context {key msg ct : Type}.

  Variable enc : key -> msg -> ct.
  Variable A : ct -> bool.

  Definition ind_world (m : msg) (k : key) : bool := A (enc k m).

  Definition ind_adv (m0 m1 : msg) (sample : list key) : Z :=
    dist_adv (ind_world m0) (ind_world m1) sample.

  Lemma ind_adv_nonneg : forall m0 m1 sample, 0 <= ind_adv m0 m1 sample.
  Proof. intros m0 m1 sample. apply dist_adv_nonneg. Qed.

  (** If encryption maps the two challenge messages to the same ciphertext under every sampled key,
      the IND advantage is 0 — the [dist_adv = 0] perfect-indistinguishability extreme. *)
  Theorem ind_adv_zero_of_enc_eq :
    forall m0 m1 sample,
      (forall k, In k sample -> enc k m0 = enc k m1) ->
      ind_adv m0 m1 sample = 0.
  Proof.
    intros m0 m1 sample Henc. apply dist_adv_zero_of_agree.
    intros k Hk. unfold ind_world. rewrite (Henc k Hk). reflexivity.
  Qed.
End INDGame.

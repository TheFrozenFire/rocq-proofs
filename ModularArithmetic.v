From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

(** * Modular Arithmetic: Parameterized Bridge Between Z and Z/pZ

    Proofs over unbounded integers (Z) are simpler and more composable.
    Many mathematical structures operate in Z/pZ for some modulus p.
    This module provides parameterized bridging lemmas that connect Z proofs
    to modular arithmetic for any positive modulus.

    Domain-specific modules should instantiate with their concrete modulus:
    - Circom circuits: BN128 scalar field prime (~2^254)
    - Tiling theory: small primes for finite field coordinates
    - Coxeter groups: modular rotation indices (mod 6, mod 12, etc.) *)

(** ** Modulus Membership *)

Section ModularArithmetic.

Variable p : Z.
Hypothesis Hp_pos : 0 < p.

(** A value is in [0, p). *)
Definition in_mod (x : Z) : Prop := 0 <= x < p.

(** ** Core Bridging Lemmas *)

(** Two in-range values are equal in Z iff they are equal mod p. *)
Theorem Z_eq_iff_mod_eq : forall a b,
  in_mod a -> in_mod b ->
  (a = b <-> a mod p = b mod p).
Proof.
  intros a b Ha Hb. split.
  - intro Heq. subst. reflexivity.
  - intro Hmod.
    assert (a mod p = a) by (apply Z.mod_small; unfold in_mod in Ha; lia).
    assert (b mod p = b) by (apply Z.mod_small; unfold in_mod in Hb; lia).
    lia.
Qed.

(** If both sides are in [0, p), mod-p equality implies Z equality. *)
Theorem mod_constraint_to_Z : forall lhs rhs,
  in_mod lhs -> in_mod rhs ->
  lhs mod p = rhs mod p ->
  lhs = rhs.
Proof.
  intros lhs rhs Hlhs Hrhs Hmod.
  apply Z_eq_iff_mod_eq; assumption.
Qed.

(** Z equality trivially implies mod-p equality. *)
Theorem Z_constraint_to_mod : forall lhs rhs,
  lhs = rhs -> lhs mod p = rhs mod p.
Proof. intros. subst. reflexivity. Qed.

(** ** No-Overflow Lemmas *)

(** Addition doesn't wrap when the sum is below p. *)
Lemma mod_add_exact : forall a b,
  in_mod a -> in_mod b -> a + b < p ->
  (a + b) mod p = a + b.
Proof.
  intros a b Ha Hb Hsum.
  apply Z.mod_small. unfold in_mod in *. lia.
Qed.

(** Multiplication doesn't wrap when the product is below p. *)
Lemma mod_mul_exact : forall a b,
  in_mod a -> in_mod b -> a * b < p ->
  (a * b) mod p = a * b.
Proof.
  intros a b Ha Hb Hprod.
  apply Z.mod_small. unfold in_mod in *.
  split; [apply Z.mul_nonneg_nonneg; lia | lia].
Qed.

(** Subtraction doesn't wrap when b <= a. *)
Lemma mod_sub_exact : forall a b,
  in_mod a -> in_mod b -> b <= a ->
  (a - b) mod p = a - b.
Proof.
  intros a b Ha Hb Hle.
  apply Z.mod_small. unfold in_mod in *. lia.
Qed.

(** ** Convenience Lemmas *)

(** A power of 2 fits when the exponent is small enough. *)
Lemma pow2_lt_mod : forall (n : nat) (bound : nat),
  2 ^ Z.of_nat bound < p ->
  (n <= bound)%nat -> 2 ^ Z.of_nat n < p.
Proof.
  intros n bound Hbound Hn.
  assert (2 ^ Z.of_nat n <= 2 ^ Z.of_nat bound).
  { apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

(** A value in [0, 2^n) is in_mod when 2^n < p. *)
Lemma in_mod_of_bound : forall x (n : nat),
  0 <= x < 2 ^ Z.of_nat n -> 2 ^ Z.of_nat n < p -> in_mod x.
Proof.
  intros x n Hx Hn. unfold in_mod. lia.
Qed.

(** Zero is in_mod. *)
Lemma in_mod_0 : in_mod 0.
Proof. unfold in_mod. lia. Qed.

(** One is in_mod when p > 1. *)
Lemma in_mod_1 : 1 < p -> in_mod 1.
Proof. unfold in_mod. lia. Qed.

(** If two values are congruent mod p, their difference is 0 mod p. *)
Lemma mod_eq_sub_zero : forall a b,
  a mod p = b mod p -> (a - b) mod p = 0.
Proof.
  intros a b Heq.
  rewrite <- Zminus_mod_idemp_l. rewrite <- Zminus_mod_idemp_r.
  rewrite Heq. rewrite Z.sub_diag. rewrite Z.mod_0_l by lia. reflexivity.
Qed.

(** x mod p is always in [0, p). *)
Lemma in_mod_modp : forall x, in_mod (x mod p).
Proof. intros. unfold in_mod. apply Z.mod_pos_bound. lia. Qed.

(** ** Proof Automation *)

(** Solve [in_mod (x mod p)] by applying [Z.mod_pos_bound]. *)
Ltac solve_in_mod :=
  unfold in_mod; split; apply Z.mod_pos_bound; lia.

(** Solve [(a - b) mod p = 0] by reducing to [a mod p = b mod p]. *)
Ltac solve_mod_zero :=
  apply mod_eq_sub_zero.

(** Solve [(x - x) mod p = 0]. *)
Ltac solve_mod_self_zero :=
  try rewrite Zminus_mod_idemp_l; rewrite Z.sub_diag;
  rewrite Z.mod_0_l by lia; reflexivity.

End ModularArithmetic.

Set Default Proof Using "Type".

(** ** Hint Databases *)

Create HintDb mod_arith discriminated.
#[export] Hint Resolve in_mod_0 : mod_arith.
#[export] Hint Resolve in_mod_modp : mod_arith.

(** ** Specific Modulus Instances *)

(** Modular arithmetic mod 2 (parity). *)
Definition mod2 := 2.
Lemma mod2_pos : 0 < mod2. Proof. unfold mod2. lia. Qed.

(** Modular arithmetic mod 6 (hexagonal rotations). *)
Definition mod6 := 6.
Lemma mod6_pos : 0 < mod6. Proof. unfold mod6. lia. Qed.

(** Modular arithmetic mod 12 (dodecagonal rotations). *)
Definition mod12 := 12.
Lemma mod12_pos : 0 < mod12. Proof. unfold mod12. lia. Qed.

(** ** Multiplicative inverses (units of Z/mZ)

    The reusable "an element with a modular inverse is left-cancellable" fact underlying every
    multiplicative/keyed cipher: affine ([x |-> a*x+b] with [a] a unit), Hill (the scalar unit
    generalized to an invertible matrix), and keyed-alphabet schemes.  If [a*ainv = 1 (mod m)],
    multiplying by [ainv] undoes multiplying by [a]. *)

Lemma mod_mul_inv_cancel :
  forall m a ainv x,
    (a * ainv) mod m = 1 ->
    (ainv * ((a * x) mod m)) mod m = x mod m.
Proof.
  intros m a ainv x Hinv.
  rewrite Zmult_mod_idemp_r.
  replace (ainv * (a * x)) with ((a * ainv) * x) by ring.
  rewrite <- Zmult_mod_idemp_l, Hinv, Z.mul_1_l.
  reflexivity.
Qed.

(** The same, on a canonical residue: recovers [x] exactly when [0 <= x < m]. *)
Lemma mod_mul_inv_cancel_small :
  forall m a ainv x,
    0 <= x < m ->
    (a * ainv) mod m = 1 ->
    (ainv * ((a * x) mod m)) mod m = x.
Proof.
  intros m a ainv x Hx Hinv.
  rewrite mod_mul_inv_cancel by exact Hinv.
  apply Z.mod_small. exact Hx.
Qed.

(** ** Affine key recovery (linear cipher = known-plaintext-breakable)

    The reusable known-plaintext linearity result for any AFFINE map [x |-> (a*x + b) mod m].  It is
    cipher-agnostic modular linear algebra, parametric over the modulus [m], so any domain project
    (e.g. the [ciphering] repo's affine / Hill cryptanalysis) can instantiate it at its concrete
    modulus.  These belong here rather than with a specific cipher because they are the general
    statement "a linear cipher is solved from two known pairs whose plaintext difference is a unit." *)

(** UNIQUENESS.  Suppose two affine keys [(a1,b1)] and [(a2,b2)] AGREE (mod m) on two plaintexts
    [p1] and [p2] whose difference [p1 - p2] is a unit (has a modular inverse [dinv]).  Then the two
    keys are EQUAL mod m.  In particular the TRUE key is the ONLY key consistent with the two observed
    pairs, so two known pairs pin the affine key -- the cipher is broken from known plaintext.

    Proof idea (pure modular linear algebra -- exactly the attack).  Subtracting the two agreement
    equations kills [b], leaving [(a1 - a2)*(p1 - p2) = 0 (mod m)].  Multiplying by [dinv] cancels
    [(p1 - p2)] (its inverse), forcing [a1 = a2 (mod m)].  Back-substituting recovers [b1 = b2]. *)
Lemma affine_key_determined :
  forall (m p1 p2 a1 b1 a2 b2 dinv : Z),
    m > 0 ->
    ((p1 - p2) * dinv) mod m = 1 ->
    (a1 * p1 + b1) mod m = (a2 * p1 + b2) mod m ->
    (a1 * p2 + b1) mod m = (a2 * p2 + b2) mod m ->
    a1 mod m = a2 mod m /\ b1 mod m = b2 mod m.
Proof.
  intros m p1 p2 a1 b1 a2 b2 dinv Hm Hinv Heq1 Heq2.
  (* Difference of the two agreement equations at each point kills b. *)
  assert (Hd1 : ((a1 * p1 + b1) - (a2 * p1 + b2)) mod m = 0).
  { rewrite Zminus_mod, Heq1, Z.sub_diag. reflexivity. }
  assert (Hd2 : ((a1 * p2 + b1) - (a2 * p2 + b2)) mod m = 0).
  { rewrite Zminus_mod, Heq2, Z.sub_diag. reflexivity. }
  (* Their difference isolates (a1-a2)*(p1-p2) = 0 (mod m). *)
  assert (Hprod : ((a1 - a2) * (p1 - p2)) mod m = 0).
  { replace ((a1 - a2) * (p1 - p2))
      with (((a1 * p1 + b1) - (a2 * p1 + b2)) - ((a1 * p2 + b1) - (a2 * p2 + b2))) by ring.
    rewrite Zminus_mod, Hd1, Hd2. reflexivity. }
  (* Multiply by dinv to cancel (p1-p2): a1 = a2 (mod m). *)
  assert (Ha : a1 mod m = a2 mod m).
  { apply Z.cong_iff_0.
    transitivity (((a1 - a2) * ((p1 - p2) * dinv)) mod m).
    - rewrite Zmult_mod, Hinv, Z.mul_1_r, Zmod_mod. reflexivity.
    - replace ((a1 - a2) * ((p1 - p2) * dinv)) with (((a1 - a2) * (p1 - p2)) * dinv) by ring.
      rewrite Zmult_mod, Hprod, Z.mul_0_l, Zmod_0_l. reflexivity. }
  split; [ exact Ha |].
  (* Back-substitute a1 = a2 into the first equation: b1 = b2 (mod m). *)
  apply Z.cong_iff_0.
  replace (b1 - b2) with (((a1 * p1 + b1) - (a2 * p1 + b2)) - (a1 - a2) * p1) by ring.
  rewrite Zminus_mod, Hd1.
  assert (Ha0 : (a1 - a2) mod m = 0) by (apply Z.cong_iff_0; exact Ha).
  rewrite Zmult_mod, Ha0, Z.mul_0_l, Zmod_0_l; simpl; reflexivity.
Qed.

(** THE ATTACKER'S FORMULA.  Given the ciphertexts [c1 = (a*p1+b) mod m] and [c2 = (a*p2+b) mod m]
    of the true key [(a,b)] on two plaintexts, and the inverse [dinv] of [p1-p2], the quantity
    [((c1 - c2) * dinv) mod m] EQUALS [a mod m] -- the attacker computes the multiplier directly.
    (The additive part is then [b = c1 - a*p1].)  This is [affine_key_determined] made
    constructive: not merely "the key is unique" but "here is the key". *)
Lemma affine_recover_a :
  forall (m a b p1 p2 dinv : Z),
    m > 0 ->
    ((p1 - p2) * dinv) mod m = 1 ->
    ((( (a * p1 + b) mod m) - ((a * p2 + b) mod m)) * dinv) mod m = a mod m.
Proof.
  intros m a b p1 p2 dinv Hm Hinv.
  rewrite Zmult_mod.
  rewrite <- Zminus_mod.
  rewrite <- Zmult_mod.
  replace ((a * p1 + b) - (a * p2 + b)) with (a * (p1 - p2)) by ring.
  replace (a * (p1 - p2) * dinv) with (a * ((p1 - p2) * dinv)) by ring.
  rewrite Zmult_mod, Hinv, Z.mul_1_r, Zmod_mod. reflexivity.
Qed.

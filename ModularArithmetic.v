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

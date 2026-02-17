From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Quadratic Field Extensions over Z

    Formalization of quadratic extensions Z[sqrt(d)] for specific values of d.
    Elements are pairs (a, b) representing a + b * sqrt(d).

    Arithmetic:
    - Addition: (a1 + b1*s) + (a2 + b2*s) = (a1+a2) + (b1+b2)*s
    - Multiplication: (a1 + b1*s)(a2 + b2*s) = (a1*a2 + d*b1*b2) + (a1*b2 + b1*a2)*s
    - Negation: -(a + b*s) = (-a) + (-b)*s
    - Conjugate: conj(a + b*s) = a + (-b)*s
    - Norm: N(a + b*s) = a^2 - d*b^2

    Used for:
    - Z[sqrt(5)]: golden ratio phi, hat inflation eigenvalue phi^2
    - Z[sqrt(15)]: spectre scaling factor 4 + sqrt(15)

    Corresponds to crates/domain/src/fields.rs in the monotiles Rust implementation. *)

(** ** Quadratic Extension Element *)

Record quad (d : Z) := mkQuad {
  q_a : Z;  (** rational part *)
  q_b : Z   (** irrational part (coefficient of sqrt(d)) *)
}.

Arguments mkQuad {d}.
Arguments q_a {d}.
Arguments q_b {d}.

(** ** Arithmetic Operations *)

Section QuadOps.

Variable d : Z.

Definition quad_zero : quad d := mkQuad 0 0.
Definition quad_one : quad d := mkQuad 1 0.

Definition quad_add (x y : quad d) : quad d :=
  mkQuad (q_a x + q_a y) (q_b x + q_b y).

Definition quad_neg (x : quad d) : quad d :=
  mkQuad (- q_a x) (- q_b x).

Definition quad_sub (x y : quad d) : quad d :=
  quad_add x (quad_neg y).

Definition quad_mul (x y : quad d) : quad d :=
  mkQuad (q_a x * q_a y + d * q_b x * q_b y)
         (q_a x * q_b y + q_b x * q_a y).

Definition quad_conj (x : quad d) : quad d :=
  mkQuad (q_a x) (- q_b x).

(** Norm: N(a + b*sqrt(d)) = a^2 - d*b^2. *)
Definition quad_norm (x : quad d) : Z :=
  q_a x * q_a x - d * q_b x * q_b x.

(** Embed a plain integer into the extension. *)
Definition quad_of_Z (n : Z) : quad d := mkQuad n 0.

(** The element sqrt(d) itself. *)
Definition quad_sqrt : quad d := mkQuad 0 1.

(** ** Ring Axioms *)

Theorem quad_add_comm : forall x y : quad d,
  quad_add x y = quad_add y x.
Proof.
  intros [a1 b1] [a2 b2]. unfold quad_add. simpl. f_equal; lia.
Qed.

Theorem quad_add_assoc : forall x y z : quad d,
  quad_add (quad_add x y) z = quad_add x (quad_add y z).
Proof.
  intros [a1 b1] [a2 b2] [a3 b3]. unfold quad_add. simpl. f_equal; lia.
Qed.

Theorem quad_add_zero_r : forall x : quad d,
  quad_add x quad_zero = x.
Proof.
  intros [a b]. unfold quad_add, quad_zero. simpl. f_equal; lia.
Qed.

Theorem quad_add_zero_l : forall x : quad d,
  quad_add quad_zero x = x.
Proof.
  intros [a b]. unfold quad_add, quad_zero. simpl. f_equal; lia.
Qed.

Theorem quad_add_neg_r : forall x : quad d,
  quad_add x (quad_neg x) = quad_zero.
Proof.
  intros [a b]. unfold quad_add, quad_neg, quad_zero. simpl. f_equal; lia.
Qed.

Theorem quad_mul_comm : forall x y : quad d,
  quad_mul x y = quad_mul y x.
Proof.
  intros [a1 b1] [a2 b2]. unfold quad_mul. simpl. f_equal; nia.
Qed.

Theorem quad_mul_assoc : forall x y z : quad d,
  quad_mul (quad_mul x y) z = quad_mul x (quad_mul y z).
Proof.
  intros [a1 b1] [a2 b2] [a3 b3]. unfold quad_mul. simpl. f_equal; nia.
Qed.

Theorem quad_mul_one_r : forall x : quad d,
  quad_mul x quad_one = x.
Proof.
  intros [a b]. unfold quad_mul, quad_one. simpl. f_equal; nia.
Qed.

Theorem quad_mul_one_l : forall x : quad d,
  quad_mul quad_one x = x.
Proof.
  intros [a b]. unfold quad_mul, quad_one, q_a, q_b.
  f_equal; lia.
Qed.

Theorem quad_mul_zero_r : forall x : quad d,
  quad_mul x quad_zero = quad_zero.
Proof.
  intros [a b]. unfold quad_mul, quad_zero, q_a, q_b.
  f_equal; lia.
Qed.

Theorem quad_mul_distrib_l : forall x y z : quad d,
  quad_mul x (quad_add y z) = quad_add (quad_mul x y) (quad_mul x z).
Proof.
  intros [a1 b1] [a2 b2] [a3 b3]. unfold quad_mul, quad_add, q_a, q_b.
  f_equal; nia.
Qed.

(** ** Conjugate Properties *)

Theorem quad_conj_involution : forall x : quad d,
  quad_conj (quad_conj x) = x.
Proof.
  intros [a b]. unfold quad_conj. simpl. f_equal; lia.
Qed.

Theorem quad_conj_add : forall x y : quad d,
  quad_conj (quad_add x y) = quad_add (quad_conj x) (quad_conj y).
Proof.
  intros [a1 b1] [a2 b2]. unfold quad_conj, quad_add. simpl. f_equal; lia.
Qed.

Theorem quad_conj_mul : forall x y : quad d,
  quad_conj (quad_mul x y) = quad_mul (quad_conj x) (quad_conj y).
Proof.
  intros [a1 b1] [a2 b2]. unfold quad_conj, quad_mul. simpl. f_equal; nia.
Qed.

(** ** Norm Properties *)

(** Norm is multiplicative: N(xy) = N(x) * N(y). *)
Theorem quad_norm_mul : forall x y : quad d,
  quad_norm (quad_mul x y) = quad_norm x * quad_norm y.
Proof.
  intros [a1 b1] [a2 b2]. unfold quad_norm, quad_mul. simpl. nia.
Qed.

(** Norm of conjugate equals norm. *)
Theorem quad_norm_conj : forall x : quad d,
  quad_norm (quad_conj x) = quad_norm x.
Proof.
  intros [a b]. unfold quad_norm, quad_conj. simpl. nia.
Qed.

(** x * conj(x) = N(x) (as a rational element). *)
Theorem quad_mul_conj : forall x : quad d,
  quad_mul x (quad_conj x) = quad_of_Z (quad_norm x).
Proof.
  intros [a b]. unfold quad_mul, quad_conj, quad_of_Z, quad_norm. simpl. f_equal; nia.
Qed.

(** sqrt(d) * sqrt(d) = d. *)
Theorem quad_sqrt_squared : quad_mul quad_sqrt quad_sqrt = quad_of_Z d.
Proof.
  unfold quad_mul, quad_sqrt, quad_of_Z. simpl. f_equal; nia.
Qed.

End QuadOps.

(** ** Z[sqrt(5)]: Golden Ratio *)

Notation "'Z5'" := (quad 5) (at level 0).

(** The golden ratio: phi = (1 + sqrt(5)) / 2.
    Since we work over Z, we represent 2*phi = 1 + sqrt(5) = (1, 1). *)
Definition two_phi : Z5 := mkQuad 1 1.

(** 2*phi squared = (2*phi)^2 = (1 + sqrt(5))^2 = 6 + 2*sqrt(5) = 2*(3 + sqrt(5)). *)
Theorem two_phi_squared :
  quad_mul 5 two_phi two_phi = mkQuad 6 2.
Proof. vm_compute. reflexivity. Qed.

(** The fundamental identity: phi^2 = phi + 1.
    In terms of 2*phi: (2*phi)^2 = 2*(2*phi) + 4, i.e., 4*phi^2 = 4*phi + 4. *)
Theorem golden_ratio_identity :
  let phi2 := quad_mul 5 two_phi two_phi in
  let rhs := quad_add 5 (quad_add 5 two_phi two_phi) (mkQuad 4 0) in
  phi2 = rhs.
Proof. vm_compute. reflexivity. Qed.

(** Hat inflation factor: phi^2 = (3 + sqrt(5)) / 2.
    In Z representation: 2 * hat_inflation = 3 + sqrt(5) = (3, 1). *)
Definition two_hat_inflation : Z5 := mkQuad 3 1.

(** hat_inflation = phi^2 = phi + 1.
    2 * hat_inflation = 2*phi + 2 = (1,1) + (2,0) = (3,1). *)
Theorem hat_inflation_equals_phi_plus_one :
  quad_add 5 two_phi (mkQuad 2 0) = two_hat_inflation.
Proof. vm_compute. reflexivity. Qed.

(** phi^2 = hat_inflation (both are (3 + sqrt(5))/2).
    In 2x representation: (2*phi)^2 = 2 * (2 * hat_inflation). *)
Theorem two_phi_sq_is_two_times_two_hat :
  quad_mul 5 two_phi two_phi = quad_add 5 two_hat_inflation two_hat_inflation.
Proof. vm_compute. reflexivity. Qed.

(** Norm of 2*phi: N(1 + sqrt(5)) = 1 - 5 = -4. *)
Theorem two_phi_norm :
  quad_norm 5 two_phi = -4.
Proof. vm_compute. reflexivity. Qed.

(** ** Z[sqrt(15)]: Spectre Scaling *)

Notation "'Z15'" := (quad 15) (at level 0).

(** Spectre area scaling factor: 4 + sqrt(15) = (4, 1). *)
Definition spectre_scaling : Z15 := mkQuad 4 1.

(** Norm of spectre scaling: N(4 + sqrt(15)) = 16 - 15 = 1. *)
Theorem spectre_scaling_norm :
  quad_norm 15 spectre_scaling = 1.
Proof. vm_compute. reflexivity. Qed.

(** Since the norm is 1, the spectre scaling factor is a unit in Z[sqrt(15)].
    Its inverse is 4 - sqrt(15) = conj(4 + sqrt(15)). *)
Theorem spectre_scaling_unit :
  quad_mul 15 spectre_scaling (quad_conj 15 spectre_scaling) =
  quad_of_Z 15 1.
Proof. vm_compute. reflexivity. Qed.

(** sqrt(15)^2 = 15. *)
Theorem sqrt15_squared :
  quad_mul 15 (quad_sqrt 15) (quad_sqrt 15) = quad_of_Z 15 15.
Proof. vm_compute. reflexivity. Qed.

(** sqrt(5)^2 = 5. *)
Theorem sqrt5_squared :
  quad_mul 5 (quad_sqrt 5) (quad_sqrt 5) = quad_of_Z 5 5.
Proof. vm_compute. reflexivity. Qed.

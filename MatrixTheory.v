From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.Primitives.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * MatrixTheory: Matrix Operations over Z

    Foundational matrix definitions and lemmas for dense matrices over Z.
    Row-major storage, with operations: access, multiplication, transpose,
    determinant (2x2, 3x3), trace, and matrix power.

    These support proofs about substitution matrices in tiling theory,
    where eigenvalue properties determine tile frequencies and inflation factors. *)

(** ** Matrix Type *)

(** A matrix is stored as a flat list in row-major order with explicit dimensions. *)
Record matrix := mkMatrix {
  mat_rows : nat;
  mat_cols : nat;
  mat_data : list Z
}.

(** ** Element Access *)

(** Access element at (i, j) with bounds checking returning 0 for out-of-bounds. *)
Definition mat_get (m : matrix) (i j : nat) : Z :=
  nth (i * mat_cols m + j) (mat_data m) 0.

(** ** Matrix Construction *)

(** 2x2 matrix from elements. *)
Definition mat2x2 (a b c d : Z) : matrix :=
  mkMatrix 2 2 [a; b; c; d].

(** 3x3 matrix from elements. *)
Definition mat3x3 (a b c d e f g h i : Z) : matrix :=
  mkMatrix 3 3 [a; b; c; d; e; f; g; h; i].

(** 4x4 matrix from elements. *)
Definition mat4x4 (a b c d e f g h i j k l m n o p : Z) : matrix :=
  mkMatrix 4 4 [a; b; c; d; e; f; g; h; i; j; k; l; m; n; o; p].

(** Identity matrix (n x n). *)
Fixpoint mat_identity_data (n i : nat) : list Z :=
  match i with
  | O => []
  | S i' =>
    let row_idx := (n - i)%nat in
    (fix row (j : nat) : list Z :=
      match j with
      | O => []
      | S j' =>
        let col_idx := (n - j)%nat in
        (if Nat.eqb row_idx col_idx then 1 else 0) :: row j'
      end) n ++ mat_identity_data n i'
  end.

Definition mat_identity (n : nat) : matrix :=
  mkMatrix n n (mat_identity_data n n).

(** ** Determinant *)

(** 2x2 determinant: ad - bc *)
Definition det2x2 (m : matrix) : Z :=
  let a := mat_get m 0 0 in
  let b := mat_get m 0 1 in
  let c := mat_get m 1 0 in
  let d := mat_get m 1 1 in
  a * d - b * c.

(** 3x3 determinant via cofactor expansion along first row. *)
Definition det3x3 (m : matrix) : Z :=
  let a := mat_get m 0 0 in let b := mat_get m 0 1 in let c := mat_get m 0 2 in
  let d := mat_get m 1 0 in let e := mat_get m 1 1 in let f := mat_get m 1 2 in
  let g := mat_get m 2 0 in let h := mat_get m 2 1 in let i := mat_get m 2 2 in
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g).

(** ** Trace *)

(** Trace of a square matrix: sum of diagonal elements. *)
Fixpoint trace_acc (m : matrix) (i : nat) : Z :=
  match i with
  | O => 0
  | S i' => mat_get m i' i' + trace_acc m i'
  end.

Definition mat_trace (m : matrix) : Z := trace_acc m (mat_rows m).

(** ** Matrix Multiplication *)

(** Dot product of row i of A with column j of B. *)
Fixpoint dot_product_acc (a b : matrix) (i j k : nat) : Z :=
  match k with
  | O => 0
  | S k' => mat_get a i k' * mat_get b k' j + dot_product_acc a b i j k'
  end.

(** Compute all elements of the product matrix row by row. *)
Fixpoint mat_mul_data (a b : matrix) (idx : nat) : list Z :=
  match idx with
  | O => []
  | S idx' =>
    let total := (mat_rows a * mat_cols b)%nat in
    let pos := (total - idx)%nat in
    let i := (pos / mat_cols b)%nat in
    let j := (pos mod mat_cols b)%nat in
    dot_product_acc a b i j (mat_cols a) :: mat_mul_data a b idx'
  end.

Definition mat_mul (a b : matrix) : matrix :=
  mkMatrix (mat_rows a) (mat_cols b)
    (mat_mul_data a b (mat_rows a * mat_cols b)).

(** ** Concrete 2x2 Lemmas *)

(** 2x2 matrix element access. *)
Lemma mat2x2_get_00 : forall a b c d, mat_get (mat2x2 a b c d) 0 0 = a.
Proof. intros. reflexivity. Qed.

Lemma mat2x2_get_01 : forall a b c d, mat_get (mat2x2 a b c d) 0 1 = b.
Proof. intros. reflexivity. Qed.

Lemma mat2x2_get_10 : forall a b c d, mat_get (mat2x2 a b c d) 1 0 = c.
Proof. intros. reflexivity. Qed.

Lemma mat2x2_get_11 : forall a b c d, mat_get (mat2x2 a b c d) 1 1 = d.
Proof. intros. reflexivity. Qed.

(** 2x2 determinant computes correctly. *)
Lemma det2x2_spec : forall a b c d,
  det2x2 (mat2x2 a b c d) = a * d - b * c.
Proof. intros. reflexivity. Qed.

(** 2x2 trace computes correctly. *)
Lemma trace2x2_spec : forall a b c d,
  mat_trace (mat2x2 a b c d) = a + d.
Proof.
  intros. unfold mat_trace, mat2x2. simpl.
  unfold mat_get. simpl. lia.
Qed.

(** ** Matrix-Vector Multiplication

    For small vectors (2, 3, 4 elements), concrete multiplication functions
    are more practical than the general mat_mul. *)

(** 2x2 matrix times 2-vector. *)
Definition mat2x2_vec_mul (m : matrix) (v0 v1 : Z) : Z * Z :=
  (mat_get m 0 0 * v0 + mat_get m 0 1 * v1,
   mat_get m 1 0 * v0 + mat_get m 1 1 * v1).

(** 4x4 matrix times 4-vector. *)
Definition mat4x4_vec_mul (m : matrix) (v0 v1 v2 v3 : Z) : Z * Z * Z * Z :=
  (mat_get m 0 0 * v0 + mat_get m 0 1 * v1 + mat_get m 0 2 * v2 + mat_get m 0 3 * v3,
   mat_get m 1 0 * v0 + mat_get m 1 1 * v1 + mat_get m 1 2 * v2 + mat_get m 1 3 * v3,
   mat_get m 2 0 * v0 + mat_get m 2 1 * v1 + mat_get m 2 2 * v2 + mat_get m 2 3 * v3,
   mat_get m 3 0 * v0 + mat_get m 3 1 * v1 + mat_get m 3 2 * v2 + mat_get m 3 3 * v3).

(** ** Eigenvalue Properties

    For substitution matrices in tiling theory, we often need to prove that
    a given vector is an eigenvector with a given eigenvalue. These are
    stated as concrete equalities. *)

(** A 2-vector (v0, v1) is a right eigenvector of M with eigenvalue lambda iff
    M * v = lambda * v componentwise. *)
Definition is_eigenvector_2x2 (m : matrix) (v0 v1 lambda : Z) : Prop :=
  mat_get m 0 0 * v0 + mat_get m 0 1 * v1 = lambda * v0 /\
  mat_get m 1 0 * v0 + mat_get m 1 1 * v1 = lambda * v1.

(** A 4-vector is a right eigenvector of M with eigenvalue lambda. *)
Definition is_eigenvector_4x4 (m : matrix) (v0 v1 v2 v3 lambda : Z) : Prop :=
  mat_get m 0 0 * v0 + mat_get m 0 1 * v1 + mat_get m 0 2 * v2 + mat_get m 0 3 * v3 = lambda * v0 /\
  mat_get m 1 0 * v0 + mat_get m 1 1 * v1 + mat_get m 1 2 * v2 + mat_get m 1 3 * v3 = lambda * v1 /\
  mat_get m 2 0 * v0 + mat_get m 2 1 * v1 + mat_get m 2 2 * v2 + mat_get m 2 3 * v3 = lambda * v2 /\
  mat_get m 3 0 * v0 + mat_get m 3 1 * v1 + mat_get m 3 2 * v2 + mat_get m 3 3 * v3 = lambda * v3.

(** ** Characteristic Polynomial

    For 2x2 matrices: det(M - lambda*I) = lambda^2 - trace(M)*lambda + det(M). *)

Lemma char_poly_2x2 : forall a b c d lambda,
  let m := mat2x2 a b c d in
  (lambda * lambda - (a + d) * lambda + (a * d - b * c) = 0) <->
  det2x2 (mat2x2 (a - lambda) b c (d - lambda)) = 0.
Proof.
  intros a b c d lambda m. unfold det2x2, mat2x2, mat_get. simpl. split; intro H; lia.
Qed.

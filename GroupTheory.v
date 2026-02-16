From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * GroupTheory: Abstract Finite Group Framework

    Provides a modular framework for axiomatizing and reasoning about
    finite groups. Designed for use with:
    - Coxeter groups (triangle groups, dihedral groups)
    - Point symmetry groups (D_n, cyclic groups)
    - Semidirect products (Z^2 ⋊ D_6 for aperiodic tilings)

    The approach follows the pattern established in CurveParams.v:
    axiomatize group operations as Parameters with group law axioms,
    then derive useful lemmas from the axioms. This is appropriate
    when the group operations involve computations that are difficult
    to express directly in Z (e.g., rotation actions on lattices). *)

(** ** Abstract Group Signature

    A Group bundles a carrier type, operations, and axioms.
    We use a module type so that concrete groups can instantiate it. *)

Module Type GroupSig.

  (** Carrier type *)
  Parameter G : Type.

  (** Group operations *)
  Parameter e : G.                   (** Identity element *)
  Parameter op : G -> G -> G.        (** Group multiplication *)
  Parameter inv : G -> G.            (** Group inverse *)

  (** Decidable equality *)
  Parameter eq_dec : forall (x y : G), {x = y} + {x <> y}.

  (** Group axioms *)
  Axiom op_assoc : forall a b c : G,
    op (op a b) c = op a (op b c).

  Axiom op_identity_r : forall a : G, op a e = a.
  Axiom op_identity_l : forall a : G, op e a = a.

  Axiom op_inverse_r : forall a : G, op a (inv a) = e.
  Axiom op_inverse_l : forall a : G, op (inv a) a = e.

End GroupSig.

(** ** Derived Group Lemmas

    Given any group satisfying GroupSig, we derive standard consequences. *)

Module GroupLemmas (Import G : GroupSig).

  (** Inverse of identity is identity. *)
  Lemma inv_e : inv e = e.
  Proof.
    assert (H : op (inv e) e = inv e) by (apply op_identity_r).
    rewrite <- H.
    rewrite op_inverse_l.
    reflexivity.
  Qed.

  (** Inverse is involutive: inv (inv a) = a. *)
  Lemma inv_inv : forall a : G, inv (inv a) = a.
  Proof.
    intro a.
    assert (H1 : op (inv (inv a)) (inv a) = e) by (apply op_inverse_l).
    assert (H2 : op (inv a) a = e) by (apply op_inverse_l).
    assert (H3 : op (inv (inv a)) (op (inv a) a) = op (inv (inv a)) e).
    { rewrite H2. reflexivity. }
    rewrite <- op_assoc in H3.
    rewrite H1 in H3.
    rewrite op_identity_l in H3.
    rewrite op_identity_r in H3.
    symmetry. exact H3.
  Qed.

  (** Inverse of a product: inv (a * b) = inv b * inv a. *)
  Lemma inv_op : forall a b : G, inv (op a b) = op (inv b) (inv a).
  Proof.
    intros a b.
    assert (Htest : op (op a b) (op (inv b) (inv a)) = e).
    {
      rewrite op_assoc.
      rewrite <- (op_assoc b (inv b) (inv a)).
      rewrite op_inverse_r.
      rewrite op_identity_l.
      rewrite op_inverse_r.
      reflexivity.
    }
    assert (Hinv : op (op a b) (inv (op a b)) = e) by (apply op_inverse_r).
    (* inv(ab) is the unique right inverse of ab *)
    assert (Huniq : op (inv b) (inv a) = inv (op a b)).
    {
      assert (H1 : op (inv (op a b)) (op (op a b) (op (inv b) (inv a))) =
                    op (inv (op a b)) e).
      { rewrite Htest. reflexivity. }
      rewrite <- op_assoc in H1.
      rewrite op_inverse_l in H1.
      rewrite op_identity_l in H1.
      rewrite op_identity_r in H1.
      exact H1.
    }
    symmetry. exact Huniq.
  Qed.

  (** Left cancellation: if a * b = a * c then b = c. *)
  Lemma op_cancel_l : forall a b c : G,
    op a b = op a c -> b = c.
  Proof.
    intros a b c Hab.
    assert (H : op (inv a) (op a b) = op (inv a) (op a c)).
    { rewrite Hab. reflexivity. }
    rewrite <- !op_assoc in H.
    rewrite !op_inverse_l in H.
    rewrite !op_identity_l in H.
    exact H.
  Qed.

  (** Right cancellation: if b * a = c * a then b = c. *)
  Lemma op_cancel_r : forall a b c : G,
    op b a = op c a -> b = c.
  Proof.
    intros a b c Hab.
    assert (H : op (op b a) (inv a) = op (op c a) (inv a)).
    { rewrite Hab. reflexivity. }
    rewrite !op_assoc in H.
    rewrite !op_inverse_r in H.
    rewrite !op_identity_r in H.
    exact H.
  Qed.

End GroupLemmas.

(** ** Finite Group Utilities

    For finite groups represented as lists of elements, we provide
    enumeration and distinctness checking over Z-encoded elements. *)

(** Check that all elements in a list are distinct (using Z encoding). *)
Fixpoint all_distinct (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: rest => ~ In x rest /\ all_distinct rest
  end.

(** The number of distinct elements equals the list length. *)
Lemma all_distinct_length : forall l : list Z,
  all_distinct l -> NoDup l.
Proof.
  induction l as [| x rest IH].
  - intros _. constructor.
  - intros [Hnotin Hdist].
    constructor.
    + exact Hnotin.
    + apply IH. exact Hdist.
Qed.

(** ** Group Element Power (Repeated Application)

    For any group operation, compute g^n by repeated multiplication. *)

Fixpoint group_pow {A : Type} (op : A -> A -> A) (e : A) (g : A) (n : nat) : A :=
  match n with
  | O => e
  | S n' => op g (group_pow op e g n')
  end.

Lemma group_pow_0 : forall {A} (op : A -> A -> A) (e g : A),
  group_pow op e g 0 = e.
Proof. intros. reflexivity. Qed.

Lemma group_pow_1 : forall {A} (op : A -> A -> A) (e g : A),
  (forall a, op a e = a) ->
  group_pow op e g 1 = g.
Proof.
  intros A op0 e0 g Hid. simpl. apply Hid.
Qed.

(** ** Semidirect Product Framework

    Many tiling symmetry groups are semidirect products: G = N ⋊ H
    where N is a normal subgroup (e.g., Z^2 translations) and H acts on N
    (e.g., D_6 point group).

    The multiplication rule is: (n1, h1) * (n2, h2) = (n1 + phi(h1)(n2), h1 * h2)
    where phi : H -> Aut(N) is the action homomorphism.

    We represent this over Z tuples for computability. *)

(** A semidirect product element: (translation, rotation, reflection).
    This is the general pattern for Z^2 ⋊ D_n groups. *)
Record semidirect_element := mkSDE {
  sde_tx : Z;       (** Translation x-component *)
  sde_ty : Z;       (** Translation y-component *)
  sde_rot : Z;      (** Rotation index (mod n for D_n) *)
  sde_refl : Z      (** Reflection flag (0 = no, 1 = yes) *)
}.

(** Equality is decidable for semidirect product elements. *)
Lemma semidirect_eq_dec : forall (a b : semidirect_element),
  {a = b} + {a <> b}.
Proof.
  intros [ax ay ar as_] [bx by_ br bs].
  destruct (Z.eq_dec ax bx); [| right; intro H; inversion H; contradiction].
  destruct (Z.eq_dec ay by_); [| right; intro H; inversion H; contradiction].
  destruct (Z.eq_dec ar br); [| right; intro H; inversion H; contradiction].
  destruct (Z.eq_dec as_ bs); [| right; intro H; inversion H; contradiction].
  left. subst. reflexivity.
Qed.

(** Two semidirect elements are equal iff all components are equal. *)
Lemma semidirect_eq_iff : forall a b : semidirect_element,
  a = b <->
  sde_tx a = sde_tx b /\ sde_ty a = sde_ty b /\
  sde_rot a = sde_rot b /\ sde_refl a = sde_refl b.
Proof.
  intros [ax ay ar as_] [bx by_ br bs]. simpl.
  split.
  - intro H. inversion H. auto.
  - intros [H1 [H2 [H3 H4]]]. subst. reflexivity.
Qed.

(** Two semidirect elements are distinct iff some component differs. *)
Lemma semidirect_neq_iff : forall a b : semidirect_element,
  a <> b <->
  sde_tx a <> sde_tx b \/ sde_ty a <> sde_ty b \/
  sde_rot a <> sde_rot b \/ sde_refl a <> sde_refl b.
Proof.
  intros a b. split.
  - intro Hneq. destruct (semidirect_eq_dec a b); [contradiction |].
    destruct a as [ax ay ar as_], b as [bx by_ br bs]. simpl.
    destruct (Z.eq_dec ax bx); [| left; assumption].
    destruct (Z.eq_dec ay by_); [| right; left; assumption].
    destruct (Z.eq_dec ar br); [| right; right; left; assumption].
    destruct (Z.eq_dec as_ bs); [| right; right; right; assumption].
    subst. exfalso. apply Hneq. reflexivity.
  - intros [H | [H | [H | H]]] Heq; apply H;
    destruct a as [ax ay ar as_], b as [bx by_ br bs];
    inversion Heq; reflexivity.
Qed.

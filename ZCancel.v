From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Cancellation over [Z]

    Positive factors cancel on the right of a product, and a chain of
    cross-multiplied inequalities is transitive. No pool or quote
    vocabulary. *)

Lemma le_cancel_pos_r :
  forall a b c, 0 < c -> a * c <= b * c -> a <= b.
Proof.
  intros a b c Hc Hab.
  apply (proj2 (Z.mul_le_mono_pos_r a b c Hc)).
  exact Hab.
Qed.

Lemma eq_cancel_pos_r :
  forall a b c, 0 < c -> a * c = b * c -> a = b.
Proof.
  intros a b c Hc Heq.
  assert (Hc0 : c <> 0) by lia.
  apply (proj1 (Z.mul_cancel_r a b c Hc0)).
  exact Heq.
Qed.

Lemma ratio_ge_trans :
  forall a b c d e f,
  0 < b -> 0 < d -> 0 < f ->
  c * b <= a * d ->
  e * d <= c * f ->
  e * b <= a * f.
Proof.
  intros a b c d e f Hb Hd Hf Hleft Hright.
  assert (H3 : c * b * f <= a * d * f).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (H4 : e * d * b <= c * f * b).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (E1 : c * b * f = c * f * b) by ring.
  assert (E2 : a * d * f = a * f * d) by ring.
  assert (E3 : e * d * b = e * b * d) by ring.
  assert (Hprod : e * b * d <= a * f * d) by lia.
  apply le_cancel_pos_r with (c := d); lia.
Qed.

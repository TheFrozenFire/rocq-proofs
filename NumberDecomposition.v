From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import RocqProofs.Primitives.

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Number Decomposition: Bit and Limb Extraction/Reconstruction

    Shared lemmas for decomposing integers into binary digits or multi-bit limbs,
    and reconstructing them. These support proofs about numeric representations
    used in both circuit verification and algebraic computations. *)

(** ** Bit Extraction *)

(** Z.testbit produces a binary value. *)
Lemma Z_testbit_binary : forall z i,
  0 <= i -> is_binary (Z.b2z (Z.testbit z i)).
Proof.
  intros z i Hi.
  destruct (Z.testbit z i); unfold is_binary; auto.
Qed.

(** Shift-and-mask equals testbit. *)
Lemma shiftr_land_1_testbit : forall inp i,
  0 <= inp -> 0 <= i ->
  Z.land (Z.shiftr inp i) 1 = Z.b2z (Z.testbit inp i).
Proof.
  intros inp i Hinp Hi.
  rewrite Z.shiftr_div_pow2 by exact Hi.
  replace 1 with (Z.ones 1) by reflexivity.
  rewrite Z.land_ones by lia.
  rewrite Z.pow_1_r.
  rewrite <- Z.testbit_spec' by exact Hi.
  reflexivity.
Qed.

(** The standard bit extraction function: map Z.testbit over [0..n). *)
Definition extract_bits (inp : Z) (n : nat) : list Z :=
  map (fun i => Z.b2z (Z.testbit inp (Z.of_nat i))) (seq 0 n).

Lemma extract_bits_length : forall inp n,
  length (extract_bits inp n) = n.
Proof.
  intros. unfold extract_bits. rewrite length_map, length_seq. reflexivity.
Qed.

(** Helper: nth into a map over seq. *)
Lemma nth_map_seq : forall (f : nat -> Z) (start len i : nat) (d : Z),
  (i < len)%nat ->
  nth i (map f (seq start len)) d = f (start + i)%nat.
Proof.
  intros f start len. revert start.
  induction len as [| len' IH]; intros start i d Hi.
  - lia.
  - simpl seq. rewrite map_cons.
    destruct i as [| i'].
    + simpl. f_equal. lia.
    + simpl nth. rewrite IH by lia. f_equal. lia.
Qed.

Lemma extract_bits_nth : forall inp n i,
  (i < n)%nat ->
  nth i (extract_bits inp n) 0 = Z.b2z (Z.testbit inp (Z.of_nat i)).
Proof.
  intros inp n i Hi.
  unfold extract_bits.
  rewrite nth_map_seq by lia. simpl. reflexivity.
Qed.

Lemma extract_bits_all_binary : forall inp n,
  0 <= inp ->
  all_binary (extract_bits inp n).
Proof.
  intros inp n Hinp.
  unfold all_binary. apply Forall_nth.
  intros i d Hi.
  rewrite extract_bits_length in Hi.
  rewrite nth_indep with (d' := 0) by (rewrite extract_bits_length; lia).
  rewrite extract_bits_nth by lia.
  apply Z_testbit_binary. lia.
Qed.

(** The tail of extract_bits is extract_bits of inp/2. *)
Lemma extract_bits_cons : forall inp n,
  extract_bits inp (S n) =
    Z.b2z (Z.testbit inp 0) :: extract_bits (inp / 2) n.
Proof.
  intros inp n.
  unfold extract_bits. simpl seq. rewrite map_cons.
  f_equal.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite !length_map, !length_seq. reflexivity.
  - intros i Hi.
    rewrite length_map, length_seq in Hi.
    rewrite !nth_map_seq by lia.
    rewrite Z.div2_bits by lia.
    f_equal. f_equal. lia.
Qed.

(** Core lemma: bits_to_num of the testbit extraction reconstructs the input. *)
Theorem bits_to_num_extract : forall (n : nat) (inp : Z),
  0 <= inp < 2 ^ Z.of_nat n ->
  bits_to_num (extract_bits inp n) = inp.
Proof.
  induction n as [| n' IH]; intros inp Hrange.
  - simpl in Hrange. assert (inp = 0) by lia. subst. reflexivity.
  - rewrite extract_bits_cons. rewrite bits_to_num_cons.
    rewrite IH.
    + (* Z.b2z (Z.testbit inp 0) + 2 * (inp / 2) = inp *)
      assert (Hmod : Z.b2z (Z.testbit inp 0) = inp mod 2).
      { rewrite Z.testbit_spec' by lia. rewrite Z.pow_0_r. rewrite Z.div_1_r.
        reflexivity. }
      rewrite Hmod.
      assert (Hdm := Z.div_mod inp 2 ltac:(lia)). lia.
    + split.
      * apply Z.div_pos; lia.
      * apply Z.div_lt_upper_bound; [lia |].
        rewrite Nat2Z.inj_succ in Hrange.
        rewrite Z.pow_succ_r in Hrange by lia. lia.
Qed.

(** Each extracted bit satisfies b * (b - 1) = 0. *)
Lemma extract_bits_binary_constraint : forall inp n i,
  0 <= inp ->
  (i < n)%nat ->
  let out := extract_bits inp n in
  nth i out 0 * (nth i out 0 - 1) = 0.
Proof.
  intros inp n i Hinp Hi out.
  subst out.
  rewrite extract_bits_nth by lia.
  apply binary_constraint.
  apply Z_testbit_binary. lia.
Qed.

(** ** Division and Modulo *)

(** Package of properties for division: q = a/b, r = a mod b. *)
Lemma div_mod_valid : forall a b,
  0 <= a -> 0 < b ->
  let q := a / b in
  let r := a mod b in
  0 <= r < b /\ 0 <= q /\ a = q * b + r.
Proof.
  intros a b Ha Hb q r.
  subst q r.
  split; [apply Z.mod_pos_bound; lia |].
  split; [apply Z.div_pos; lia |].
  assert (Hdm := Z.div_mod a b ltac:(lia)). lia.
Qed.

(** Constraint form: a = q * b + r with 0 <= r < b. *)
Lemma div_mod_constraint : forall a b,
  0 <= a -> 0 < b ->
  a = (a / b) * b + a mod b /\ 0 <= a mod b < b.
Proof.
  intros a b Ha Hb.
  split.
  - assert (Hdm := Z.div_mod a b ltac:(lia)). lia.
  - apply Z.mod_pos_bound. lia.
Qed.

(** ** Carry Propagation Steps *)

(** A single carry propagation step: split sum into (low bits, carry). *)
Definition carry_step (sum : Z) (n : nat) : Z * Z :=
  (sum mod 2 ^ Z.of_nat n, sum / 2 ^ Z.of_nat n).

Lemma carry_step_valid : forall sum n,
  0 <= sum ->
  let '(out, carry) := carry_step sum n in
  sum = out + carry * 2 ^ Z.of_nat n /\
  0 <= out < 2 ^ Z.of_nat n /\
  0 <= carry.
Proof.
  intros sum n Hsum.
  unfold carry_step.
  assert (Hpow : 0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
  split.
  - assert (Hdm := Z.div_mod sum (2 ^ Z.of_nat n) ltac:(lia)). lia.
  - split; [apply Z.mod_pos_bound; lia |].
    apply Z.div_pos; lia.
Qed.

(** When sum < 2^(n+1), the carry is binary (0 or 1). *)
Lemma carry_step_binary : forall sum n,
  0 <= sum < 2 ^ Z.of_nat (n + 1) ->
  is_binary (snd (carry_step sum n)).
Proof.
  intros sum n Hrange.
  unfold carry_step. simpl snd.
  assert (Hpow : 0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hq : 0 <= sum / 2 ^ Z.of_nat n) by (apply Z.div_pos; lia).
  assert (Hq_bound : sum / 2 ^ Z.of_nat n < 2).
  { apply Z.div_lt_upper_bound; [lia |].
    rewrite Nat2Z.inj_add in Hrange.
    replace (Z.of_nat n + Z.of_nat 1) with (Z.of_nat n + 1) in Hrange by lia.
    rewrite Z.pow_add_r in Hrange by lia.
    simpl Z.pow at 2 in Hrange. lia. }
  unfold is_binary. lia.
Qed.

(** ** Limb Decomposition *)

(** Extract k n-bit limbs from a number (little-endian).
    Inverse of limbs_to_num: num_to_limbs v n k = [v mod 2^n; (v/2^n) mod 2^n; ...] *)
Definition num_to_limbs (v : Z) (n k : nat) : list Z :=
  map (fun i => (v / 2 ^ (Z.of_nat n * Z.of_nat i)) mod 2 ^ Z.of_nat n) (seq 0 k).

Lemma num_to_limbs_length : forall v n k,
  length (num_to_limbs v n k) = k.
Proof.
  intros. unfold num_to_limbs. rewrite length_map, length_seq. reflexivity.
Qed.

Lemma num_to_limbs_nth : forall v n k i,
  (i < k)%nat ->
  nth i (num_to_limbs v n k) 0 =
    (v / 2 ^ (Z.of_nat n * Z.of_nat i)) mod 2 ^ Z.of_nat n.
Proof.
  intros v n k i Hi.
  unfold num_to_limbs.
  rewrite nth_map_seq by lia. f_equal.
Qed.

Lemma num_to_limbs_range : forall v n k i,
  0 <= v -> (i < k)%nat ->
  0 <= nth i (num_to_limbs v n k) 0 < 2 ^ Z.of_nat n.
Proof.
  intros v n k i Hv Hi.
  rewrite num_to_limbs_nth by lia.
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

(** Decomposition: num_to_limbs (S k) = first limb :: num_to_limbs of shifted value. *)
Lemma num_to_limbs_cons : forall v n k,
  num_to_limbs v n (S k) =
    (v mod 2 ^ Z.of_nat n) :: num_to_limbs (v / 2 ^ Z.of_nat n) n k.
Proof.
  intros v n k.
  unfold num_to_limbs. simpl seq. rewrite map_cons.
  f_equal.
  - f_equal. rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r. reflexivity.
  - apply nth_ext with (d := 0) (d' := 0).
    + rewrite !length_map, !length_seq. reflexivity.
    + intros i Hi.
      rewrite length_map, length_seq in Hi.
      rewrite !nth_map_seq by lia.
      replace (0 + i)%nat with i by lia.
      replace (1 + i)%nat with (S i) by lia.
      rewrite Nat2Z.inj_succ, Z.mul_succ_r.
      rewrite Z.pow_add_r by lia.
      rewrite Z.mul_comm.
      rewrite <- Zdiv_Zdiv by (apply Z.lt_le_incl; apply Z.pow_pos_nonneg; lia).
      reflexivity.
Qed.

(** Core correctness: limbs_to_num (num_to_limbs v n k) = v when 0 <= v < 2^(n*k). *)
Theorem num_to_limbs_correct : forall (k : nat) (v : Z) (n : nat),
  0 <= v < 2 ^ (Z.of_nat n * Z.of_nat k) ->
  limbs_to_num n (num_to_limbs v n k) = v.
Proof.
  induction k as [| k' IH]; intros v n Hrange.
  - simpl in Hrange. rewrite Z.mul_0_r in Hrange.
    assert (v = 0) by lia. subst. reflexivity.
  - rewrite num_to_limbs_cons, limbs_to_num_cons.
    assert (Hpow : 0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
    rewrite IH.
    + (* v mod 2^n + 2^n * (v / 2^n) = v *)
      assert (Hdm := Z.div_mod v (2 ^ Z.of_nat n) ltac:(lia)). lia.
    + (* 0 <= v / 2^n < 2^(n*k') *)
      split.
      * apply Z.div_pos; lia.
      * apply Z.div_lt_upper_bound; [lia |].
        rewrite Nat2Z.inj_succ, Z.mul_succ_r in Hrange.
        rewrite Z.pow_add_r in Hrange by lia. lia.
Qed.

From Stdlib Require Import ZArith.
From Stdlib Require Import Znumtheory.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
Import ListNotations.

Open Scope Z_scope.

(** * Coefficient polynomials over [Z], low term first

    Horner evaluation, addition, convolution, the identity
    [P^e − X], degree, division by [X − a], the prime roots
    bound, and degree of sum / product / [P^e − X] (upper
    bounds, and exact when there is no cancellation).
    Reusable; GRA / SLP files instantiate these.
    Polynomial GCD over [Z/NZ] is not in this file. *)

(** ** Evaluation and ring operations *)

Fixpoint poly_eval (cs : list Z) (x : Z) : Z :=
  match cs with
  | nil => 0
  | c :: rest => c + x * poly_eval rest x
  end.

Fixpoint map_mul (k : Z) (cs : list Z) : list Z :=
  match cs with
  | nil => nil
  | c :: rest => (k * c) :: map_mul k rest
  end.

Lemma poly_eval_map_mul :
  forall k cs x,
    poly_eval (map_mul k cs) x = k * poly_eval cs x.
Proof.
  intros k cs x.
  induction cs as [|c rest IH]; simpl; lia.
Qed.

Fixpoint poly_add (a b : list Z) : list Z :=
  match a, b with
  | nil, _ => b
  | _, nil => a
  | ha :: ta, hb :: tb => (ha + hb) :: poly_add ta tb
  end.

Lemma poly_eval_add :
  forall a b x,
    poly_eval (poly_add a b) x = poly_eval a x + poly_eval b x.
Proof.
  intros a.
  induction a as [|ha ta IH]; intros b x.
  - simpl. lia.
  - destruct b as [|hb tb]; simpl; try lia.
    rewrite IH. lia.
Qed.

Definition poly_shift (a : list Z) : list Z := 0 :: a.

Lemma poly_eval_shift :
  forall a x, poly_eval (poly_shift a) x = x * poly_eval a x.
Proof. intros. unfold poly_shift. simpl. lia. Qed.

Fixpoint poly_mul (a b : list Z) : list Z :=
  match a with
  | nil => nil
  | ha :: ta => poly_add (map_mul ha b) (poly_shift (poly_mul ta b))
  end.

Theorem poly_eval_mul :
  forall a b x,
    poly_eval (poly_mul a b) x = poly_eval a x * poly_eval b x.
Proof.
  intros a.
  induction a as [|ha ta IH]; intros b x.
  - simpl. lia.
  - simpl.
    rewrite poly_eval_add, poly_eval_map_mul, poly_eval_shift, IH.
    ring.
Qed.

Definition poly_sub (a b : list Z) : list Z :=
  poly_add a (map_mul (-1) b).

Lemma poly_eval_sub :
  forall a b x,
    poly_eval (poly_sub a b) x = poly_eval a x - poly_eval b x.
Proof.
  intros a b x. unfold poly_sub.
  rewrite poly_eval_add, poly_eval_map_mul. lia.
Qed.

Fixpoint poly_pow (P : list Z) (e : nat) : list Z :=
  match e with
  | O => [1]
  | S e' => poly_mul P (poly_pow P e')
  end.

Lemma poly_eval_pow :
  forall P e x,
    poly_eval (poly_pow P e) x = Z.pow (poly_eval P x) (Z.of_nat e).
Proof.
  intros P e x.
  induction e as [|e IH].
  - unfold poly_pow.
    change (poly_eval [1] x) with (1 + x * 0).
    change (Z.of_nat 0%nat) with 0%Z.
    assert (Z.pow (poly_eval P x) 0 = 1) as Hz by reflexivity.
    rewrite Hz. ring.
  - cbn [poly_pow]. rewrite poly_eval_mul, IH.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    ring.
Qed.

Definition poly_X : list Z := [0; 1].

Lemma poly_eval_X : forall x, poly_eval poly_X x = x.
Proof.
  intros x. unfold poly_X.
  change (poly_eval (0 :: 1 :: nil) x) with (0 + x * (1 + x * 0)).
  ring.
Qed.

Definition poly_Pe_minus_X (P : list Z) (e : nat) : list Z :=
  poly_sub (poly_pow P e) poly_X.

Lemma poly_eval_Pe_minus_X :
  forall P e x,
    poly_eval (poly_Pe_minus_X P e) x =
      Z.pow (poly_eval P x) (Z.of_nat e) - x.
Proof.
  intros P e x. unfold poly_Pe_minus_X.
  rewrite poly_eval_sub, poly_eval_pow, poly_eval_X. reflexivity.
Qed.

(** ** Last nonzero coefficient *)

Fixpoint poly_last (cs : list Z) : Z :=
  match cs with
  | nil => 0
  | c :: rest =>
      let l := poly_last rest in
      if l =? 0 then c else l
  end.

Lemma poly_last_nil : poly_last nil = 0.
Proof. reflexivity. Qed.

(** ** Monomials [X^n] *)

Fixpoint zeros (n : nat) : list Z :=
  match n with
  | O => nil
  | S n' => 0 :: zeros n'
  end.

Definition poly_Xn (n : nat) : list Z := zeros n ++ [1].

Lemma poly_eval_zeros :
  forall n x, poly_eval (zeros n) x = 0.
Proof.
  intros n x. induction n as [|n IH]; simpl; lia.
Qed.

Lemma poly_eval_Xn :
  forall n x, poly_eval (poly_Xn n) x = Z.pow x (Z.of_nat n).
Proof.
  intros n x. unfold poly_Xn.
  induction n as [|n IH].
  - unfold zeros, app, poly_eval.
    assert (Z.pow x (Z.of_nat 0%nat) = 1) as Hz by reflexivity.
    rewrite Hz. ring.
  - change (zeros (S n) ++ [1]) with (0 :: zeros n ++ [1]).
    change (poly_eval (0 :: zeros n ++ [1]) x) with
      (0 + x * poly_eval (zeros n ++ [1]) x).
    rewrite IH.
    replace (Z.of_nat (S n)) with (Z.succ (Z.of_nat n)) by (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite Z.pow_succ_r by lia. ring.
Qed.

Lemma poly_last_zeros_one :
  forall n, poly_last (zeros n ++ [1]) = 1.
Proof.
  intros n. induction n as [|n IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma poly_last_Xn : forall n, poly_last (poly_Xn n) = 1.
Proof. intros. unfold poly_Xn. apply poly_last_zeros_one. Qed.

Lemma nth_zeros :
  forall n i, (i < n)%nat -> nth i (zeros n) 0 = 0.
Proof.
  intros n. induction n as [|n IH]; intros i Hi.
  - lia.
  - destruct i as [|i]; simpl; [reflexivity|].
    apply IH. lia.
Qed.

Lemma nth_Xn_linear :
  forall e,
    (2 <= e)%nat ->
    nth 1%nat (poly_Xn e) 0 = 0.
Proof.
  intros e He. unfold poly_Xn.
  destruct e as [|e]; [lia|].
  destruct e as [|e]; [lia|].
  simpl. reflexivity.
Qed.

Lemma length_zeros : forall n, length (zeros n) = n.
Proof. intros n. induction n; simpl; lia. Qed.

(** ** [a^e ≠ 2] for [e ≥ 2] *)

Lemma pow_ge_2_ge_4 :
  forall a (e : nat),
    2 <= a ->
    (2 <= e)%nat ->
    4 <= Z.pow a (Z.of_nat e).
Proof.
  intros a e Ha He.
  transitivity (Z.pow 2 (Z.of_nat e)).
  - transitivity (Z.pow 2 2).
    + change (Z.pow 2 2) with 4. lia.
    + apply Z.pow_le_mono_r; lia.
  - apply Z.pow_le_mono_l; lia.
Qed.

Lemma pow_neg_base :
  forall b (e : nat),
    0 <= b ->
    Z.pow (- b) (Z.of_nat e) =
      Z.pow (-1) (Z.of_nat e) * Z.pow b (Z.of_nat e).
Proof.
  intros b e Hb.
  induction e as [|e IH].
  - change (Z.of_nat 0%nat) with 0%Z.
    assert (Z.pow (- b) 0 = 1) as Hz1 by reflexivity.
    assert (Z.pow (-1) 0 = 1) as Hz2 by reflexivity.
    assert (Z.pow b 0 = 1) as Hz3 by reflexivity.
    rewrite Hz1, Hz2, Hz3. lia.
  - replace (Z.of_nat (S e)) with (Z.succ (Z.of_nat e)) by (rewrite Nat2Z.inj_succ; reflexivity).
    rewrite !Z.pow_succ_r by lia.
    rewrite IH. ring.
Qed.

Lemma pow_abs_neg :
  forall a (e : nat),
    a < 0 ->
    Z.pow a (Z.of_nat e) =
      Z.pow (-1) (Z.of_nat e) * Z.pow (Z.abs a) (Z.of_nat e).
Proof.
  intros a e Hn.
  pose (b := Z.abs a).
  assert (Hb : 0 <= b) by (unfold b; lia).
  assert (Haeq : a = - b) by (unfold b; lia).
  transitivity (Z.pow (- b) (Z.of_nat e)).
  - rewrite Haeq. reflexivity.
  - rewrite (pow_neg_base b e Hb). unfold b. reflexivity.
Qed.

Lemma Z_pow_neg1_is_pm1 :
  forall n, 0 <= n -> Z.pow (-1) n = 1 \/ Z.pow (-1) n = -1.
Proof.
  intros n Hn.
  destruct (Z.even n) eqn:Eev.
  - left.
    apply Z.even_spec in Eev. destruct Eev as [k Hk].
    rewrite Hk, Z.pow_mul_r, Z.pow_2_r by lia.
    replace ((-1) * (-1)) with 1 by lia.
    apply Z.pow_1_l. nia.
  - right.
    assert (Z.odd n = true) as Hodd.
    { rewrite <- Z.negb_even, Eev. reflexivity. }
    apply Z.odd_spec in Hodd. destruct Hodd as [k Hk].
    rewrite Hk.
    replace (2 * k + 1) with (Z.succ (2 * k)) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite Z.pow_mul_r, Z.pow_2_r by lia.
    replace ((-1) * (-1)) with 1 by lia.
    rewrite Z.pow_1_l by nia. lia.
Qed.

Theorem no_integer_eth_power_is_two :
  forall a (e : nat),
    (2 <= e)%nat ->
    Z.pow a (Z.of_nat e) <> 2.
Proof.
  intros a e He Heq.
  destruct (Z.lt_trichotomy a 0) as [Hn | [Hz | Hp]].
  - rewrite pow_abs_neg in Heq by exact Hn.
    destruct (Z.le_gt_cases (Z.abs a) 1) as [Habs1 | Habs2].
    + assert (Z.abs a = 1) as Habs by lia.
      rewrite Habs in Heq.
      rewrite Z.pow_1_l in Heq by lia.
      pose proof (Z_pow_neg1_is_pm1 (Z.of_nat e) ltac:(lia)) as Hpm.
      lia.
    + pose proof (pow_ge_2_ge_4 (Z.abs a) e ltac:(lia) He) as Hge.
      pose proof (Z.pow_nonneg (Z.abs a) (Z.of_nat e) ltac:(lia)).
      pose proof (Z_pow_neg1_is_pm1 (Z.of_nat e) ltac:(lia)) as Hpm.
      lia.
  - subst a.
    destruct e as [|e']; [lia|].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Heq by lia. lia.
  - destruct (Z.le_gt_cases a 1) as [Ha1 | Ha2].
    + assert (a = 1) as Haeq by lia. rewrite Haeq in Heq.
      rewrite Z.pow_1_l in Heq by lia. lia.
    + pose proof (pow_ge_2_ge_4 a e ltac:(lia) He). lia.
Qed.

(** Evaluation at 2 shows [P^e − X] is not the zero function over [Z],
    hence not the zero polynomial, for every [e ≥ 2]. *)
Theorem Pe_minus_X_eval_2_nonzero :
  forall P e,
    (2 <= e)%nat ->
    poly_eval (poly_Pe_minus_X P e) 2 <> 0.
Proof.
  intros P e He.
  rewrite poly_eval_Pe_minus_X.
  intro H.
  apply (no_integer_eth_power_is_two (poly_eval P 2) e He).
  lia.
Qed.

Theorem Pe_minus_X_not_all_zero_at_2 :
  forall P e,
    (2 <= e)%nat ->
    poly_eval (poly_Pe_minus_X P e) 2 = 6 ->
    6 <> 0.
Proof. intros. lia. Qed.

(** Pin: [X^3 − X] at 2 is 6, linear coeff [−1]. *)
Lemma poly_eval_X3_minus_X :
  forall a, poly_eval (poly_Pe_minus_X poly_X 3%nat) a = a * a * a - a.
Proof.
  intros a. rewrite poly_eval_Pe_minus_X, poly_eval_X.
  change (Z.of_nat 3%nat) with (Z.succ (Z.succ 1)).
  rewrite !Z.pow_succ_r, Z.pow_1_r by lia. ring.
Qed.

Theorem X3_minus_X_eval_2 :
  poly_eval (poly_Pe_minus_X poly_X 3%nat) 2 = 6.
Proof. rewrite poly_eval_X3_minus_X. lia. Qed.

Theorem X3_minus_X_nth1 :
  nth 1%nat (poly_Pe_minus_X poly_X 3%nat) 0 = -1.
Proof. vm_compute. reflexivity. Qed.

Theorem const42_Pe_minus_X_nth1 :
  nth 1%nat (poly_Pe_minus_X [42] 3%nat) 0 = -1.
Proof. vm_compute. reflexivity. Qed.

Theorem const42_Pe_minus_X_nth0 :
  nth 0%nat (poly_Pe_minus_X [42] 3%nat) 0 = 74088.
Proof. vm_compute. reflexivity. Qed.

(** AM09 leading-term obstruction for rationals [P/Q]:
    [e · deg P ≠ 1 + e · deg Q] when [e > 1]. *)
Theorem rational_Pe_minus_XQe_leading :
  forall e dp dq,
    1 < e ->
    e * dp <> 1 + e * dq.
Proof.
  intros e dp dq He Heq.
  assert (e * (dp - dq) = 1) as H1 by lia.
  destruct (Z.eq_dec (dp - dq) 0) as [Hz | Hnz].
  - rewrite Hz in H1. lia.
  - assert (Z.abs (dp - dq) >= 1) by lia.
    assert (Z.abs (e * (dp - dq)) >= Z.abs e) as Hge.
    { rewrite Z.abs_mul. pose proof (Z.abs_pos (dp - dq)). nia. }
    rewrite H1 in Hge. pose proof (Z.abs_eq e ltac:(lia)). lia.
Qed.

(** Linear coeff of [X^e − X] is [−1] for [e ≥ 2], so a modulus
    [N > 1] cannot divide every coefficient. *)
Lemma nth_poly_sub_linear :
  forall a b,
    nth 1%nat (poly_sub a b) 0 =
      nth 1%nat a 0 + (-1) * nth 1%nat b 0.
Proof.
  intros a b. unfold poly_sub, map_mul.
  destruct a as [|a0 a']; simpl.
  - destruct b as [|b0 b']; simpl.
    + reflexivity.
    + destruct b' as [|b1 b'']; simpl; lia.
  - destruct a' as [|a1 a'']; simpl.
    + destruct b as [|b0 b']; simpl.
      * reflexivity.
      * destruct b' as [|b1 b'']; simpl; lia.
    + destruct b as [|b0 b']; simpl.
      * lia.
      * destruct b' as [|b1 b'']; simpl; lia.
Qed.

Lemma nth1_poly_X : nth 1%nat poly_X 0 = 1.
Proof. reflexivity. Qed.

Theorem Xe_minus_X_linear_coeff :
  forall e,
    (2 <= e)%nat ->
    nth 1%nat (poly_sub (poly_Xn e) poly_X) 0 = -1.
Proof.
  intros e He.
  rewrite nth_poly_sub_linear, nth_Xn_linear, nth1_poly_X by exact He.
  lia.
Qed.

Theorem Xe_minus_X_last :
  forall e, poly_last (poly_Xn e) = 1.
Proof. intros. apply poly_last_Xn. Qed.

(** ** Degree and division by [X − a]

    Low-term-first.  [P(X) = (X − a) Q(X) + P(a)] over [Z]. *)

Fixpoint poly_degree_go (cs : list Z) (idx best : nat) : nat :=
  match cs with
  | nil => best
  | c :: rest =>
      poly_degree_go rest (S idx) (if c =? 0 then best else idx)
  end.

Definition poly_degree (cs : list Z) : nat :=
  poly_degree_go cs 0%nat 0%nat.

Definition poly_is_zero (cs : list Z) : bool :=
  forallb (fun z => z =? 0) cs.

Fixpoint poly_div_Xa (P : list Z) (a : Z) : list Z * Z :=
  match P with
  | nil => ([], 0)
  | c :: rest =>
      let qr := poly_div_Xa rest a in
      (snd qr :: fst qr, c + a * snd qr)
  end.

Lemma poly_div_Xa_eval :
  forall P a x,
    poly_eval P x =
      (x - a) * poly_eval (fst (poly_div_Xa P a)) x + snd (poly_div_Xa P a).
Proof.
  intros P a x. induction P as [|c rest IH]; simpl.
  - ring.
  - destruct (poly_div_Xa rest a) as [Qrest rrest] eqn:Hqr.
    simpl in IH. simpl.
    rewrite IH. ring.
Qed.

Lemma poly_div_Xa_rem :
  forall P a, snd (poly_div_Xa P a) = poly_eval P a.
Proof.
  intros P a. induction P as [|c rest IH]; simpl.
  - reflexivity.
  - destruct (poly_div_Xa rest a) as [Qrest rrest] eqn:Hqr.
    simpl in IH. simpl. rewrite IH. reflexivity.
Qed.

Lemma poly_eval_diff_factor :
  forall P a x,
    poly_eval P x - poly_eval P a =
      (x - a) * poly_eval (fst (poly_div_Xa P a)) x.
Proof.
  intros P a x.
  rewrite (poly_div_Xa_eval P a x), poly_div_Xa_rem. ring.
Qed.

Lemma poly_eval_cong :
  forall P a x m,
    (m | x - a) ->
    (m | poly_eval P x - poly_eval P a).
Proof.
  intros P a x m Hm.
  rewrite poly_eval_diff_factor.
  apply Z.divide_mul_l. exact Hm.
Qed.

Lemma poly_degree_nil : poly_degree [] = 0%nat.
Proof. reflexivity. Qed.

Lemma poly_is_zero_eval :
  forall P x, poly_is_zero P = true -> poly_eval P x = 0.
Proof.
  intros P x H.
  induction P as [|c rest IH]; simpl in *; [reflexivity|].
  apply Bool.andb_true_iff in H. destruct H as [Hc Hr].
  unfold Z.eqb in Hc. destruct c; try discriminate. rewrite IH by exact Hr. ring.
Qed.

Lemma poly_degree_go_zero :
  forall cs idx best,
    poly_is_zero cs = true ->
    poly_degree_go cs idx best = best.
Proof.
  intros cs. induction cs as [|c rest IH]; intros idx best Hz.
  - reflexivity.
  - simpl in Hz. apply Bool.andb_true_iff in Hz. destruct Hz as [Hc Hr].
    unfold Z.eqb in Hc. destruct c; try discriminate. simpl. apply IH. exact Hr.
Qed.

Lemma poly_degree_go_ignore_best :
  forall cs idx b1 b2,
    poly_is_zero cs = false ->
    poly_degree_go cs idx b1 = poly_degree_go cs idx b2.
Proof.
  intros cs. induction cs as [|c rest IH]; intros idx b1 b2 Hnz.
  - discriminate.
  - simpl. destruct (c =? 0) eqn:Hc.
    + destruct (poly_is_zero rest) eqn:Hr.
      * change (poly_is_zero (c :: rest)) with ((c =? 0) && poly_is_zero rest) in Hnz.
        rewrite Hc, Hr in Hnz. discriminate.
      * apply IH. reflexivity.
    + reflexivity.
Qed.

Lemma poly_degree_go_shift :
  forall cs idx best,
    poly_is_zero cs = false ->
    poly_degree_go cs (S idx) best = S (poly_degree_go cs idx best).
Proof.
  intros cs. induction cs as [|c rest IH]; intros idx best Hnz.
  - discriminate.
  - simpl. destruct (c =? 0) eqn:Hc.
    + destruct (poly_is_zero rest) eqn:Hr.
      * change (poly_is_zero (c :: rest)) with ((c =? 0) && poly_is_zero rest) in Hnz.
        rewrite Hc, Hr in Hnz. discriminate.
      * apply IH. reflexivity.
    + destruct (poly_is_zero rest) eqn:Hr.
      * rewrite !poly_degree_go_zero by exact Hr. reflexivity.
      * rewrite (IH (S idx) (S idx)); [|reflexivity].
        rewrite (poly_degree_go_ignore_best rest (S idx) (S idx) idx).
        2: rewrite Hr; reflexivity.
        reflexivity.
Qed.

Lemma poly_degree_cons_nonzero_tail :
  forall c rest,
    poly_is_zero rest = false ->
    poly_degree (c :: rest) = S (poly_degree rest).
Proof.
  intros c rest Hnz.
  unfold poly_degree. simpl.
  rewrite (poly_degree_go_shift rest 0%nat (if c =? 0 then 0%nat else 0%nat) Hnz).
  destruct (c =? 0); reflexivity.
Qed.

Theorem poly_degree_X3_minus_X :
  poly_degree (poly_Pe_minus_X poly_X 3%nat) = 3%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem poly_degree_X7_minus_X :
  poly_degree (poly_Pe_minus_X poly_X 7%nat) = 7%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma poly_mul_singletons :
  forall a b, poly_mul [a] [b] = [a * b].
Proof. intros. unfold poly_mul, map_mul, poly_shift, poly_add. simpl. f_equal. lia. Qed.

Lemma poly_pow_singleton :
  forall c e, poly_pow [c] e = [Z.pow c (Z.of_nat e)].
Proof.
  intros c e. induction e as [|e IH].
  - reflexivity.
  - cbn [poly_pow]. rewrite IH, poly_mul_singletons.
    f_equal. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Theorem const_Pe_minus_X_nth1 :
  forall c (e : nat),
    nth 1%nat (poly_Pe_minus_X [c] e) 0 = -1.
Proof.
  intros c e. unfold poly_Pe_minus_X. rewrite poly_pow_singleton.
  unfold poly_sub, map_mul, poly_add, poly_X. simpl. lia.
Qed.

(** ** Prime roots bound

    If [P] vanishes at more distinct residues mod a prime [p]
    than [poly_degree P], then [p] divides every coefficient.
    The bound is strict: [X^{p−1} − 1] vanishes on [𝔽_p*] and
    is not the zero polynomial mod [p]. *)

Lemma poly_is_zero_cons :
  forall c rest, poly_is_zero (c :: rest) = (c =? 0) && poly_is_zero rest.
Proof. reflexivity. Qed.

Lemma poly_is_zero_nth :
  forall P i, poly_is_zero P = true -> nth i P 0 = 0.
Proof.
  intros P. induction P as [|c rest IH]; intros i Hz.
  - destruct i; reflexivity.
  - simpl in Hz. apply Bool.andb_true_iff in Hz. destruct Hz as [Hc Hr].
    unfold Z.eqb in Hc. destruct c; try discriminate.
    destruct i as [|i]; [reflexivity|]. apply IH. exact Hr.
Qed.

Lemma poly_div_Xa_zero :
  forall P a,
    poly_is_zero P = true ->
    poly_is_zero (fst (poly_div_Xa P a)) = true /\ snd (poly_div_Xa P a) = 0.
Proof.
  intros P a Hz. revert a Hz.
  induction P as [|c rest IH]; intros a Hz.
  - simpl. split; reflexivity.
  - rewrite poly_is_zero_cons in Hz.
    apply Bool.andb_true_iff in Hz. destruct Hz as [Hc Hr].
    apply Z.eqb_eq in Hc. subst c.
    specialize (IH a Hr).
    simpl. destruct (poly_div_Xa rest a) as [Qrest rrest] eqn:Hqr.
    destruct IH as [HQ0 Hr0].
    simpl in HQ0, Hr0. subst rrest.
    split.
    + change (poly_is_zero (0 :: Qrest) = true).
      rewrite poly_is_zero_cons.
      apply Bool.andb_true_iff. split; [reflexivity | exact HQ0].
    + simpl. lia.
Qed.

Lemma poly_divides_from_div :
  forall P a p,
    (forall i, (p | nth i (fst (poly_div_Xa P a)) 0)) ->
    (p | snd (poly_div_Xa P a)) ->
    forall i, (p | nth i P 0).
Proof.
  intros P a p. induction P as [|c rest IH]; intros HQ Hr i.
  - destruct i; apply Z.divide_0_r.
  - simpl in HQ, Hr.
    destruct (poly_div_Xa rest a) as [Qrest rrest] eqn:Hqr.
    simpl in HQ, Hr.
    assert (Hrr : (p | rrest)) by (specialize (HQ 0%nat); simpl in HQ; exact HQ).
    assert (HQrest : forall j, (p | nth j Qrest 0)) by
      (intros j; specialize (HQ (S j)); simpl in HQ; exact HQ).
    assert (Hc : (p | c)).
    { pose proof (Z.divide_mul_r p a rrest Hrr) as Hmul.
      pose proof (Z.divide_sub_r p (c + a * rrest) (a * rrest) Hr Hmul) as Hsub.
      replace (c + a * rrest - a * rrest) with c in Hsub by ring.
      exact Hsub. }
    destruct i as [|i]; [simpl; exact Hc|].
    simpl. apply IH.
    + intros j. simpl. exact (HQrest j).
    + simpl. exact Hrr.
Qed.

Lemma poly_degree_div_drop :
  forall P a,
    poly_is_zero (fst (poly_div_Xa P a)) = false ->
    (poly_degree (fst (poly_div_Xa P a)) < poly_degree P)%nat.
Proof.
  intros P. induction P as [|c rest IH]; intros a HzQ.
  - simpl in HzQ. discriminate.
  - simpl. destruct (poly_div_Xa rest a) as [Qrest rrest] eqn:Hqr.
    simpl. simpl in HzQ.
    destruct (poly_is_zero rest) eqn:Hrest.
    + pose proof (poly_div_Xa_zero rest a Hrest) as Hzrest.
      rewrite Hqr in Hzrest. simpl in Hzrest.
      destruct Hzrest as [HQ0 Hr0]. subst rrest.
      rewrite Hqr in HzQ. simpl in HzQ. rewrite HQ0 in HzQ.
      discriminate.
    + rewrite (poly_degree_cons_nonzero_tail c rest Hrest).
      destruct (poly_is_zero Qrest) eqn:HQrest.
      * unfold poly_degree. simpl.
        rewrite (poly_degree_go_zero Qrest 1%nat (if rrest =? 0 then 0%nat else 0%nat) HQrest).
        destruct (rrest =? 0); lia.
      * rewrite (poly_degree_cons_nonzero_tail rrest Qrest HQrest).
        assert (Hlt : (poly_degree Qrest < poly_degree rest)%nat).
        { replace Qrest with (fst (poly_div_Xa rest a)) by (rewrite Hqr; reflexivity).
          apply (IH a). rewrite Hqr; simpl; exact HQrest. }
        lia.
Qed.

Fixpoint pairwise_distinct_mod (p : Z) (rs : list Z) : Prop :=
  match rs with
  | nil => True
  | a :: rest =>
      Forall (fun b => ~ (p | b - a)) rest /\
      pairwise_distinct_mod p rest
  end.

Lemma Zprime_div_mul :
  forall p a b, Z.prime p -> (p | a * b) -> (p | a) \/ (p | b).
Proof.
  intros p a b Hp Hab.
  apply (Z.divide_prime_mul a b p Hp). exact Hab.
Qed.

Lemma poly_div_other_root :
  forall p P a b,
    Z.prime p ->
    (p | poly_eval P a) ->
    (p | poly_eval P b) ->
    ~ (p | b - a) ->
    (p | poly_eval (fst (poly_div_Xa P a)) b).
Proof.
  intros p P a b Hp Ha Hb Hne.
  pose proof (poly_eval_diff_factor P a b) as Hdiff.
  assert (Hsub : (p | poly_eval P b - poly_eval P a)) by
    (apply Z.divide_sub_r; [exact Hb | exact Ha]).
  rewrite Hdiff in Hsub.
  destruct (Zprime_div_mul p (b - a) (poly_eval (fst (poly_div_Xa P a)) b) Hp Hsub)
    as [Hba | HQ]; [exfalso; apply Hne; exact Hba | exact HQ].
Qed.

Lemma poly_div_roots_quotient :
  forall p P a roots,
    Z.prime p ->
    Forall (fun b => ~ (p | b - a)) roots ->
    (p | poly_eval P a) ->
    Forall (fun b => (p | poly_eval P b)) roots ->
    Forall (fun b => (p | poly_eval (fst (poly_div_Xa P a)) b)) roots.
Proof.
  intros p P a roots Hp.
  induction roots as [|b rest IH]; intros Hdist Ha Hall.
  - constructor.
  - apply Forall_cons.
    + apply (poly_div_other_root p P a b Hp Ha);
        [apply Forall_inv in Hall; exact Hall
        |apply Forall_inv in Hdist; exact Hdist].
    + apply IH.
      * apply Forall_inv_tail in Hdist. exact Hdist.
      * exact Ha.
      * apply Forall_inv_tail in Hall. exact Hall.
Qed.

Theorem poly_prime_roots_divides :
  forall (p : Z) (roots : list Z) (P : list Z),
    Z.prime p ->
    pairwise_distinct_mod p roots ->
    (poly_degree P < length roots)%nat ->
    Forall (fun a => (p | poly_eval P a)) roots ->
    forall i, (p | nth i P 0).
Proof.
  intros p roots P Hp.
  revert P.
  induction roots as [|a roots' IH]; intros P Hdist Hdeg Hall i.
  - simpl in Hdeg. lia.
  - destruct (poly_is_zero P) eqn:HzP.
    + rewrite (poly_is_zero_nth P i HzP). apply Z.divide_0_r.
    + set (Q := fst (poly_div_Xa P a)).
      set (r := snd (poly_div_Xa P a)).
      assert (Hr : (p | r)).
      { unfold r. rewrite poly_div_Xa_rem. apply Forall_inv in Hall. exact Hall. }
      destruct (poly_is_zero Q) eqn:HzQ.
      * apply (poly_divides_from_div P a p).
        -- intros j. unfold Q in HzQ. rewrite (poly_is_zero_nth _ j HzQ).
           apply Z.divide_0_r.
        -- exact Hr.
      * destruct Hdist as [Hfa Hdist'].
        apply (poly_divides_from_div P a p).
        -- intros j. unfold Q in HzQ.
           apply (IH (fst (poly_div_Xa P a)) Hdist').
           ++ pose proof (poly_degree_div_drop P a HzQ) as Hdrop.
              simpl in Hdeg. lia.
           ++ apply (poly_div_roots_quotient p P a roots' Hp Hfa).
              ** apply Forall_inv in Hall. exact Hall.
              ** apply Forall_inv_tail in Hall. exact Hall.
        -- exact Hr.
Qed.

(** ** Degree of sum, product, and [P^e − X]

    Upper bounds: cancellation can drop degree.  Enough for the
    nodiv-tape window [e · deg P < p−1]. *)

Lemma poly_degree_nth_le :
  forall P i, nth i P 0 <> 0 -> (i <= poly_degree P)%nat.
Proof.
  intros P. induction P as [|c rest IH]; intros i Hnz.
  - destruct i; simpl in Hnz; lia.
  - destruct i as [|i]; [lia|].
    simpl in Hnz.
    destruct (poly_is_zero rest) eqn:Hr.
    + rewrite (poly_is_zero_nth rest i Hr) in Hnz. lia.
    + rewrite (poly_degree_cons_nonzero_tail c rest Hr).
      apply le_n_S. apply IH. exact Hnz.
Qed.

Lemma poly_degree_leading :
  forall P, poly_is_zero P = false -> nth (poly_degree P) P 0 <> 0.
Proof.
  intros P. induction P as [|c rest IH]; intros Hnz.
  - discriminate.
  - destruct (poly_is_zero rest) eqn:Hr.
    + rewrite poly_is_zero_cons in Hnz. rewrite Hr in Hnz. simpl in Hnz.
      destruct (c =? 0) eqn:Hc; [discriminate|].
      unfold poly_degree. simpl.
      rewrite poly_degree_go_zero by exact Hr.
      rewrite Hc. apply Z.eqb_neq. exact Hc.
    + rewrite (poly_degree_cons_nonzero_tail c rest Hr). simpl.
      apply IH. reflexivity.
Qed.

Lemma nth_poly_add :
  forall a b i, nth i (poly_add a b) 0 = nth i a 0 + nth i b 0.
Proof.
  intros a. induction a as [|ha ta IH]; intros b i.
  - simpl. destruct b; destruct i; simpl; lia.
  - destruct b as [|hb tb].
    + simpl. destruct i; lia.
    + destruct i as [|i]; simpl; [lia | apply IH].
Qed.

Lemma nth_map_mul :
  forall k cs i, nth i (map_mul k cs) 0 = k * nth i cs 0.
Proof.
  intros k cs. induction cs as [|c rest IH]; intros i.
  - destruct i; simpl; lia.
  - destruct i as [|i]; simpl; [lia | apply IH].
Qed.

Lemma poly_degree_zero :
  forall P, poly_is_zero P = true -> poly_degree P = 0%nat.
Proof.
  intros P Hz. unfold poly_degree. apply poly_degree_go_zero. exact Hz.
Qed.

Lemma poly_degree_add_le :
  forall a b,
    (poly_degree (poly_add a b) <= Nat.max (poly_degree a) (poly_degree b))%nat.
Proof.
  intros a b.
  destruct (poly_is_zero (poly_add a b)) eqn:Hz.
  - rewrite (poly_degree_zero _ Hz). lia.
  - pose proof (poly_degree_leading _ Hz) as Hlead.
    rewrite nth_poly_add in Hlead.
    assert (nth (poly_degree (poly_add a b)) a 0 <> 0 \/
            nth (poly_degree (poly_add a b)) b 0 <> 0) by nia.
    destruct H as [Ha | Hb].
    + apply poly_degree_nth_le in Ha. lia.
    + apply poly_degree_nth_le in Hb. lia.
Qed.

Lemma poly_degree_map_mul_le :
  forall k A, (poly_degree (map_mul k A) <= poly_degree A)%nat.
Proof.
  intros k A.
  destruct (poly_is_zero (map_mul k A)) eqn:Hz.
  - rewrite (poly_degree_zero _ Hz). lia.
  - pose proof (poly_degree_leading _ Hz) as Hlead.
    rewrite nth_map_mul in Hlead.
    assert (nth (poly_degree (map_mul k A)) A 0 <> 0) by nia.
    apply poly_degree_nth_le in H. exact H.
Qed.

Lemma poly_degree_shift_le :
  forall A, (poly_degree (poly_shift A) <= S (poly_degree A))%nat.
Proof.
  intros A. unfold poly_shift.
  destruct (poly_is_zero A) eqn:Hz.
  - rewrite (poly_degree_zero A Hz).
    unfold poly_degree. simpl.
    rewrite (poly_degree_go_zero A 1%nat 0%nat Hz). lia.
  - rewrite (poly_degree_cons_nonzero_tail 0 A Hz). lia.
Qed.

Lemma poly_is_zero_map_mul_0 :
  forall cs, poly_is_zero (map_mul 0 cs) = true.
Proof. induction cs as [|x xs IH]; [reflexivity|]. simpl. exact IH. Qed.

Lemma poly_is_zero_add :
  forall a b,
    poly_is_zero a = true ->
    poly_is_zero b = true ->
    poly_is_zero (poly_add a b) = true.
Proof.
  intros a. induction a as [|ha ta IH]; intros b Ha Hb.
  - simpl. exact Hb.
  - rewrite poly_is_zero_cons in Ha.
    apply Bool.andb_true_iff in Ha. destruct Ha as [Hha Hta].
    apply Z.eqb_eq in Hha. subst ha.
    destruct b as [|hb tb].
    + simpl. exact Hta.
    + rewrite poly_is_zero_cons in Hb.
      apply Bool.andb_true_iff in Hb. destruct Hb as [Hhb Htb].
      apply Z.eqb_eq in Hhb. subst hb.
      simpl. apply IH; [exact Hta | exact Htb].
Qed.

Lemma poly_mul_zero_l :
  forall A B, poly_is_zero A = true -> poly_is_zero (poly_mul A B) = true.
Proof.
  intros A B. induction A as [|c rest IH]; intros Hz.
  - reflexivity.
  - rewrite poly_is_zero_cons in Hz.
    apply Bool.andb_true_iff in Hz. destruct Hz as [Hc Hr].
    apply Z.eqb_eq in Hc. subst c. simpl.
    apply poly_is_zero_add.
    + apply poly_is_zero_map_mul_0.
    + unfold poly_shift. rewrite poly_is_zero_cons. simpl. apply IH. exact Hr.
Qed.

Lemma poly_degree_mul_le :
  forall A B,
    (poly_degree (poly_mul A B) <= poly_degree A + poly_degree B)%nat.
Proof.
  intros A B. induction A as [|ha ta IH].
  - simpl. unfold poly_degree. simpl. lia.
  - simpl.
    pose proof (poly_degree_add_le (map_mul ha B) (poly_shift (poly_mul ta B))) as Hadd.
    pose proof (poly_degree_map_mul_le ha B) as Hmap.
    pose proof (poly_degree_shift_le (poly_mul ta B)) as Hsh.
    destruct (poly_is_zero ta) eqn:Hta.
    + unfold poly_degree at 2. simpl.
      rewrite (poly_degree_go_zero ta 1%nat (if ha =? 0 then 0%nat else 0%nat) Hta).
      destruct (ha =? 0); simpl;
        (assert (Hzs : poly_is_zero (poly_shift (poly_mul ta B)) = true) by
           (unfold poly_shift; rewrite poly_is_zero_cons; simpl;
            apply poly_mul_zero_l; exact Hta);
         rewrite (poly_degree_zero _ Hzs) in Hadd; lia).
    + rewrite (poly_degree_cons_nonzero_tail ha ta Hta). lia.
Qed.

Lemma poly_degree_pow_le :
  forall P e, (poly_degree (poly_pow P e) <= e * poly_degree P)%nat.
Proof.
  intros P e. induction e as [|e IH].
  - simpl. unfold poly_degree, poly_pow. simpl. lia.
  - cbn [poly_pow].
    pose proof (poly_degree_mul_le P (poly_pow P e)) as Hm.
    lia.
Qed.

Lemma poly_degree_X_is_1 : poly_degree poly_X = 1%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma poly_degree_sub_le :
  forall a b,
    (poly_degree (poly_sub a b) <= Nat.max (poly_degree a) (poly_degree b))%nat.
Proof.
  intros a b. unfold poly_sub.
  pose proof (poly_degree_add_le a (map_mul (-1) b)) as Hadd.
  pose proof (poly_degree_map_mul_le (-1) b) as Hmap.
  lia.
Qed.

Lemma poly_degree_Pe_minus_X_le :
  forall P e,
    (poly_degree (poly_Pe_minus_X P e) <=
       Nat.max (e * poly_degree P) 1)%nat.
Proof.
  intros P e. unfold poly_Pe_minus_X, poly_sub.
  pose proof (poly_degree_add_le (poly_pow P e) (map_mul (-1) poly_X)) as Hadd.
  pose proof (poly_degree_pow_le P e) as Hpow.
  pose proof (poly_degree_map_mul_le (-1) poly_X) as Hmap.
  rewrite poly_degree_X_is_1 in Hmap.
  lia.
Qed.

Theorem poly_degree_Pe_minus_X_e3_degP_le3_lt10 :
  forall P,
    (poly_degree P <= 3)%nat ->
    (poly_degree (poly_Pe_minus_X P 3%nat) < 10)%nat.
Proof.
  intros P Hd.
  pose proof (poly_degree_Pe_minus_X_le P 3%nat) as Hle.
  assert ((3 * poly_degree P <= 9)%nat) by lia.
  lia.
Qed.

(** ** Exact degree (no cancellation)

    [Z] is an integral domain: the leading coefficient of a
    product is the product of leadings, so [deg(PQ) = deg P + deg Q]
    when both are nonzero.  A sum keeps [Nat.max] when the
    degrees strictly differ.  [deg(P^e − X) = e · deg P] when
    that is strictly greater than 1. *)

Lemma poly_nth_above :
  forall P i, (poly_degree P < i)%nat -> nth i P 0 = 0.
Proof.
  intros P i Hlt.
  destruct (Z.eq_dec (nth i P 0) 0) as [Hz|Hnz]; [exact Hz|].
  apply poly_degree_nth_le in Hnz. lia.
Qed.

Lemma nth_poly_shift_0 :
  forall A, nth 0%nat (poly_shift A) 0 = 0.
Proof. reflexivity. Qed.

Lemma nth_poly_shift_S :
  forall A i, nth (S i) (poly_shift A) 0 = nth i A 0.
Proof. intros A i. unfold poly_shift. reflexivity. Qed.

Lemma poly_is_zero_shift :
  forall A, poly_is_zero (poly_shift A) = poly_is_zero A.
Proof.
  intros A. unfold poly_shift. rewrite poly_is_zero_cons. reflexivity.
Qed.

Lemma poly_degree_shift :
  forall A,
    poly_is_zero A = false ->
    poly_degree (poly_shift A) = S (poly_degree A).
Proof.
  intros A Hz. unfold poly_shift.
  apply poly_degree_cons_nonzero_tail. exact Hz.
Qed.

Lemma poly_degree_cons_zero_tail :
  forall c rest,
    poly_is_zero rest = true ->
    poly_degree (c :: rest) = 0%nat.
Proof.
  intros c rest Hz. unfold poly_degree. simpl.
  rewrite (poly_degree_go_zero rest 1%nat (if c =? 0 then 0%nat else 0%nat) Hz).
  destruct (c =? 0); reflexivity.
Qed.

Lemma poly_is_zero_X : poly_is_zero poly_X = false.
Proof. reflexivity. Qed.

Lemma poly_is_zero_map_mul :
  forall k A,
    k <> 0 ->
    poly_is_zero (map_mul k A) = poly_is_zero A.
Proof.
  intros k A Hk. induction A as [|c rest IH]; [reflexivity|].
  simpl. rewrite IH.
  destruct (c =? 0) eqn:Hc; destruct (k * c =? 0) eqn:Hkc; try reflexivity.
  - apply Z.eqb_eq in Hc. subst c. rewrite Z.mul_0_r in Hkc. discriminate.
  - apply Z.eqb_neq in Hc. apply Z.eqb_eq in Hkc.
    apply Z.mul_eq_0 in Hkc. destruct Hkc as [Hk0 | Hc0]; [lia | contradiction].
Qed.

Lemma poly_degree_map_mul :
  forall k A,
    k <> 0 ->
    poly_degree (map_mul k A) = poly_degree A.
Proof.
  intros k A Hk.
  destruct (poly_is_zero A) eqn:Hz.
  - rewrite (poly_degree_zero A Hz).
    apply poly_degree_zero.
    rewrite poly_is_zero_map_mul by exact Hk. exact Hz.
  - pose proof (poly_degree_map_mul_le k A) as Hle.
    pose proof (poly_degree_leading A Hz) as Hlead.
    assert (nth (poly_degree A) (map_mul k A) 0 <> 0).
    { rewrite nth_map_mul. nia. }
    apply poly_degree_nth_le in H. lia.
Qed.

Lemma poly_degree_add :
  forall a b,
    poly_degree a <> poly_degree b ->
    poly_degree (poly_add a b) = Nat.max (poly_degree a) (poly_degree b).
Proof.
  intros a b Hne.
  pose proof (poly_degree_add_le a b) as Hle.
  destruct (lt_dec (poly_degree a) (poly_degree b)) as [Hlt | Hnlt].
  - assert (Hb : poly_is_zero b = false).
    { destruct (poly_is_zero b) eqn:Hz; [|reflexivity].
      rewrite (poly_degree_zero b Hz) in Hlt. lia. }
    pose proof (poly_degree_leading b Hb) as Hlead.
    assert (Hnz : nth (poly_degree b) (poly_add a b) 0 <> 0).
    { rewrite nth_poly_add, (poly_nth_above a (poly_degree b) Hlt). nia. }
    apply poly_degree_nth_le in Hnz. lia.
  - apply Nat.nlt_ge in Hnlt.
    assert (Hlt : (poly_degree b < poly_degree a)%nat) by lia.
    assert (Ha : poly_is_zero a = false).
    { destruct (poly_is_zero a) eqn:Hz; [|reflexivity].
      rewrite (poly_degree_zero a Hz) in Hlt. lia. }
    pose proof (poly_degree_leading a Ha) as Hlead.
    assert (Hnz : nth (poly_degree a) (poly_add a b) 0 <> 0).
    { rewrite nth_poly_add, (poly_nth_above b (poly_degree a) Hlt). nia. }
    apply poly_degree_nth_le in Hnz. lia.
Qed.

Lemma poly_mul_leading :
  forall A B,
    poly_is_zero A = false ->
    poly_is_zero B = false ->
    nth (poly_degree A + poly_degree B)%nat (poly_mul A B) 0 =
      nth (poly_degree A) A 0 * nth (poly_degree B) B 0.
Proof.
  intros A. induction A as [|ha ta IH]; intros B HA HB.
  - discriminate.
  - cbn [poly_mul].
    destruct (poly_is_zero ta) eqn:Hta.
    + rewrite (poly_degree_cons_zero_tail ha ta Hta).
      rewrite poly_is_zero_cons in HA. rewrite Hta in HA. simpl in HA.
      destruct (ha =? 0) eqn:Hha; [discriminate|].
      apply Z.eqb_neq in Hha.
      cbn [Nat.add].
      rewrite nth_poly_add, nth_map_mul.
      assert (Hzs : poly_is_zero (poly_shift (poly_mul ta B)) = true).
      { rewrite poly_is_zero_shift. apply poly_mul_zero_l. exact Hta. }
      rewrite (poly_is_zero_nth _ (poly_degree B) Hzs).
      simpl. lia.
    + rewrite (poly_degree_cons_nonzero_tail ha ta Hta).
      change (S (poly_degree ta) + poly_degree B)%nat with
        (S (poly_degree ta + poly_degree B))%nat.
      rewrite nth_poly_add.
      assert (Habove :
        (poly_degree (map_mul ha B) < S (poly_degree ta + poly_degree B))%nat).
      { pose proof (poly_degree_map_mul_le ha B). lia. }
      rewrite (poly_nth_above (map_mul ha B) _ Habove).
      rewrite nth_poly_shift_S, (IH B eq_refl HB).
      simpl. lia.
Qed.

Lemma poly_mul_nonzero :
  forall A B,
    poly_is_zero A = false ->
    poly_is_zero B = false ->
    poly_is_zero (poly_mul A B) = false.
Proof.
  intros A B HA HB.
  destruct (poly_is_zero (poly_mul A B)) eqn:Hz; [|reflexivity].
  pose proof (poly_mul_leading A B HA HB) as Hlead.
  pose proof (poly_degree_leading A HA) as Ha.
  pose proof (poly_degree_leading B HB) as Hb.
  pose proof (poly_is_zero_nth (poly_mul A B)
                (poly_degree A + poly_degree B)%nat Hz) as Hzth.
  rewrite Hzth in Hlead. nia.
Qed.

Lemma poly_degree_mul :
  forall A B,
    poly_is_zero A = false ->
    poly_is_zero B = false ->
    poly_degree (poly_mul A B) = (poly_degree A + poly_degree B)%nat.
Proof.
  intros A B HA HB.
  pose proof (poly_degree_mul_le A B) as Hle.
  pose proof (poly_mul_leading A B HA HB) as Hlead.
  pose proof (poly_degree_leading A HA) as Ha.
  pose proof (poly_degree_leading B HB) as Hb.
  assert (Hnz : nth (poly_degree A + poly_degree B)%nat (poly_mul A B) 0 <> 0)
    by nia.
  apply poly_degree_nth_le in Hnz. lia.
Qed.

Lemma poly_pow_nonzero :
  forall P e,
    poly_is_zero P = false ->
    poly_is_zero (poly_pow P e) = false.
Proof.
  intros P e HP. induction e as [|e IH].
  - reflexivity.
  - cbn [poly_pow]. apply poly_mul_nonzero; [exact HP | exact IH].
Qed.

Lemma poly_degree_pow :
  forall P e,
    poly_is_zero P = false ->
    poly_degree (poly_pow P e) = (e * poly_degree P)%nat.
Proof.
  intros P e HP. induction e as [|e IH].
  - reflexivity.
  - cbn [poly_pow].
    rewrite (poly_degree_mul P (poly_pow P e) HP (poly_pow_nonzero P e HP)).
    rewrite IH. lia.
Qed.

Lemma poly_degree_Pe_minus_X :
  forall P e,
    poly_is_zero P = false ->
    (1 < e * poly_degree P)%nat ->
    poly_degree (poly_Pe_minus_X P e) = (e * poly_degree P)%nat.
Proof.
  intros P e HP Hgt. unfold poly_Pe_minus_X, poly_sub.
  rewrite poly_degree_add.
  - rewrite (poly_degree_pow P e HP).
    rewrite (poly_degree_map_mul (-1) poly_X) by lia.
    rewrite poly_degree_X_is_1.
    lia.
  - rewrite (poly_degree_pow P e HP).
    rewrite (poly_degree_map_mul (-1) poly_X) by lia.
    rewrite poly_degree_X_is_1.
    lia.
Qed.

Theorem poly_degree_XX_is_2 :
  poly_degree (poly_mul poly_X poly_X) = 2%nat.
Proof.
  rewrite (poly_degree_mul poly_X poly_X poly_is_zero_X poly_is_zero_X).
  rewrite poly_degree_X_is_1. reflexivity.
Qed.

Theorem poly_degree_X2_pow3_is_6 :
  poly_degree (poly_pow (poly_mul poly_X poly_X) 3%nat) = 6%nat.
Proof.
  rewrite poly_degree_pow by
    (apply poly_mul_nonzero; apply poly_is_zero_X).
  rewrite poly_degree_XX_is_2. reflexivity.
Qed.

Theorem poly_degree_X6_minus_X :
  poly_degree (poly_Pe_minus_X (poly_mul poly_X poly_X) 3%nat) = 6%nat.
Proof.
  rewrite poly_degree_Pe_minus_X.
  - rewrite poly_degree_XX_is_2. reflexivity.
  - apply poly_mul_nonzero; apply poly_is_zero_X.
  - rewrite poly_degree_XX_is_2. lia.
Qed.

Lemma poly_is_zero_X3 : poly_is_zero (poly_pow poly_X 3%nat) = false.
Proof. apply poly_pow_nonzero. apply poly_is_zero_X. Qed.

Theorem poly_degree_X3_is_3 :
  poly_degree (poly_pow poly_X 3%nat) = 3%nat.
Proof.
  rewrite poly_degree_pow by apply poly_is_zero_X.
  rewrite poly_degree_X_is_1. reflexivity.
Qed.

Theorem poly_degree_X9_minus_X :
  poly_degree (poly_Pe_minus_X (poly_pow poly_X 3%nat) 3%nat) = 9%nat.
Proof.
  rewrite poly_degree_Pe_minus_X.
  - rewrite poly_degree_X3_is_3. reflexivity.
  - apply poly_is_zero_X3.
  - rewrite poly_degree_X3_is_3. lia.
Qed.

Theorem X6_minus_X_nth1 :
  nth 1%nat (poly_Pe_minus_X (poly_mul poly_X poly_X) 3%nat) 0 = -1.
Proof. vm_compute. reflexivity. Qed.

Theorem X9_minus_X_nth1 :
  nth 1%nat (poly_Pe_minus_X (poly_pow poly_X 3%nat) 3%nat) 0 = -1.
Proof. vm_compute. reflexivity. Qed.

Theorem X6_minus_X_eval_2 :
  poly_eval (poly_Pe_minus_X (poly_mul poly_X poly_X) 3%nat) 2 = 62.
Proof. vm_compute. reflexivity. Qed.

Theorem X9_minus_X_eval_2 :
  poly_eval (poly_Pe_minus_X (poly_pow poly_X 3%nat) 3%nat) 2 = 510.
Proof. vm_compute. reflexivity. Qed.

(** ** [X^n − 1]

    Degree [n] for [n ≥ 1], constant [−1], leading [1].  Used to
    bound the exponent of [𝔽_p*]: more than [n] roots forces
    [p] to divide every coefficient, hence divide [1]. *)

Lemma poly_Xn_nonzero : forall n, poly_is_zero (poly_Xn n) = false.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - unfold poly_Xn. change (zeros (S n) ++ [1]) with (0 :: zeros n ++ [1]).
    rewrite poly_is_zero_cons. simpl. exact IH.
Qed.

Lemma poly_degree_Xn : forall n, poly_degree (poly_Xn n) = n.
Proof.
  intros n. induction n as [|n IH].
  - reflexivity.
  - unfold poly_Xn. change (zeros (S n) ++ [1]) with (0 :: zeros n ++ [1]).
    rewrite (poly_degree_cons_nonzero_tail 0 (zeros n ++ [1])).
    + change (zeros n ++ [1]) with (poly_Xn n). rewrite IH. reflexivity.
    + exact (poly_Xn_nonzero n).
Qed.

Lemma nth_Xn :
  forall n i,
    nth i (poly_Xn n) 0 = if Nat.eq_dec i n then 1 else 0.
Proof.
  intros n. induction n as [|n IH]; intros i.
  - destruct i as [|i]; simpl.
    + destruct (Nat.eq_dec 0%nat 0%nat); [reflexivity | lia].
    + destruct (Nat.eq_dec (S i) 0%nat); [lia | destruct i; reflexivity].
  - unfold poly_Xn. change (zeros (S n) ++ [1]) with (0 :: zeros n ++ [1]).
    destruct i as [|i]; simpl.
    + destruct (Nat.eq_dec 0%nat (S n)); [lia | reflexivity].
    + change (zeros n ++ [1]) with (poly_Xn n). rewrite IH.
      destruct (Nat.eq_dec i n) as [Heq | Hne];
        destruct (Nat.eq_dec (S i) (S n)) as [HeqS | HneS];
        try reflexivity; lia.
Qed.

Definition poly_Xn_minus_1 (n : nat) : list Z := poly_sub (poly_Xn n) [1].

Lemma poly_eval_Xn_minus_1 :
  forall n x, poly_eval (poly_Xn_minus_1 n) x = Z.pow x (Z.of_nat n) - 1.
Proof.
  intros n x. unfold poly_Xn_minus_1.
  rewrite poly_eval_sub, poly_eval_Xn. unfold poly_eval. lia.
Qed.

Lemma poly_degree_Xn_minus_1 :
  forall n, (0 < n)%nat -> poly_degree (poly_Xn_minus_1 n) = n.
Proof.
  intros n Hn. unfold poly_Xn_minus_1, poly_sub.
  rewrite poly_degree_add.
  - rewrite poly_degree_Xn, (poly_degree_map_mul (-1) [1]) by lia.
    change (poly_degree [1]) with 0%nat. lia.
  - rewrite poly_degree_Xn, (poly_degree_map_mul (-1) [1]) by lia.
    change (poly_degree [1]) with 0%nat. lia.
Qed.

Lemma Xn_minus_1_nth0 :
  forall n, (1 <= n)%nat -> nth 0%nat (poly_Xn_minus_1 n) 0 = -1.
Proof.
  intros n Hn. unfold poly_Xn_minus_1, poly_sub.
  rewrite nth_poly_add, nth_map_mul, nth_Xn.
  destruct n as [|n]; [lia|]. simpl. lia.
Qed.

Lemma Xn_minus_1_leading :
  forall n, (1 <= n)%nat -> nth n (poly_Xn_minus_1 n) 0 = 1.
Proof.
  intros n Hn. unfold poly_Xn_minus_1, poly_sub.
  rewrite nth_poly_add, nth_map_mul, nth_Xn.
  destruct n as [|n]; [lia|].
  destruct (Nat.eq_dec (S n) (S n)) as [_ | Hne]; [| lia].
  cbn [nth map_mul]. destruct n; reflexivity.
Qed.


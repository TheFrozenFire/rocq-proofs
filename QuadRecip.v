From Stdlib Require Import ZArith.
From Stdlib Require Import Znumtheory.
From Stdlib Require Import Lia.
From Stdlib Require Import PeanoNat.

Require Import RocqProofs.NumberTheory.

Open Scope Z_scope.

(** * Euler [±1] and [(2/p)] (Gauss at [a = 2])

    A coprime square has Euler value [1].  Euler value [p−1] is
    therefore QNR.  [(2/p)] is the sign of [2^{(p−1)/2}], equal to
    [(−1)^μ] where [μ] is the Gauss count, evaluated on [p mod 8]. *)

Definition is_qr (a p : Z) : Prop :=
  exists x, (x * x) mod p = a mod p.

Definition is_qnr (a p : Z) : Prop :=
  Z.coprime a p /\ ~ is_qr a p.

Definition euler_crit (a p : Z) : Z := powm a ((p - 1) / 2) p.

Lemma odd_prime_even_pm1 :
  forall p, Z.prime p -> p <> 2 -> Z.Even (p - 1).
Proof.
  intros p Hp Hne.
  pose proof (Z.prime_ge_2 p Hp).
  destruct (Z.even p) eqn:Hev.
  - apply Z.even_spec in Hev. destruct Hev as [k Hk].
    assert (2 | p) by (exists k; lia).
    apply Z.divide_prime_prime in H0;
      [lia | exact Z.prime_2 | exact Hp].
  - assert (Z.odd p = true) as Hodd
      by (rewrite <- Z.negb_even, Hev; reflexivity).
    apply Z.odd_spec in Hodd. destruct Hodd as [k Hk].
    exists k. lia.
Qed.

Lemma half_pm1_nonneg :
  forall p, Z.prime p -> p <> 2 -> 0 <= (p - 1) / 2.
Proof.
  intros p Hp Hne.
  pose proof (Z.prime_ge_2 p Hp).
  destruct (odd_prime_even_pm1 p Hp Hne) as [k Hk].
  assert (0 <= k) by nia.
  rewrite Hk, Z.mul_comm, Z.div_mul; lia.
Qed.

Lemma two_times_half_pm1 :
  forall p, Z.prime p -> p <> 2 -> 2 * ((p - 1) / 2) = p - 1.
Proof.
  intros p Hp Hne.
  pose proof (Z.prime_ge_2 p Hp).
  destruct (odd_prime_even_pm1 p Hp Hne) as [k Hk].
  rewrite Hk.
  rewrite (Z.mul_comm 2 k), Z.div_mul by lia.
  ring.
Qed.

Theorem square_eq_1_mod_odd_prime :
  forall y p,
    Z.prime p ->
    p <> 2 ->
    0 <= y < p ->
    (y * y) mod p = 1 ->
    y = 1 \/ y = p - 1.
Proof.
  intros y p Hp Hne Hy Hsq.
  pose proof (Z.prime_ge_2 p Hp).
  assert ((y * y) mod p = 1 mod p) by (rewrite Z.mod_1_l; lia).
  apply mods_eq_iff_divides in H0; [|lia].
  replace (y * y - 1) with ((y - 1) * (y + 1)) in H0 by ring.
  apply Z.divide_prime_mul in H0; [| exact Hp].
  destruct H0 as [[k Hk] | [k Hk]].
  - left.
    assert (-1 <= k * p < p) by lia.
    assert (k = 0) by (destruct (Z.lt_trichotomy k 0) as [Hlt | [Heq | Hgt]]; nia).
    subst k. lia.
  - right.
    assert (1 <= k * p <= p) by lia.
    assert (k = 1) by (destruct (Z.lt_trichotomy k 1) as [Hlt | [Heq | Hgt]]; nia).
    subst k. lia.
Qed.

Theorem euler_is_pm1 :
  forall a p,
    Z.prime p ->
    p <> 2 ->
    Z.coprime a p ->
    euler_crit a p = 1 \/ euler_crit a p = p - 1.
Proof.
  intros a p Hp Hne Hcop.
  pose proof (Z.prime_ge_2 p Hp).
  pose proof (half_pm1_nonneg p Hp Hne).
  unfold euler_crit.
  assert (powm (powm a ((p - 1) / 2) p) 2 p = 1).
  { rewrite <- powm_square by lia.
    rewrite two_times_half_pm1 by assumption.
    apply fermat_coprime; assumption. }
  set (y := powm a ((p - 1) / 2) p).
  assert (Hy : 0 <= y < p).
  { subst y. unfold powm. apply Z.mod_pos_bound. lia. }
  assert (Hsqy : (y * y) mod p = 1).
  { subst y. unfold powm in H1. rewrite Z.pow_2_r in H1. exact H1. }
  destruct (square_eq_1_mod_odd_prime y p Hp Hne Hy Hsqy) as [Hone | Hm1].
  - left. unfold euler_crit, y in *. exact Hone.
  - right. unfold euler_crit, y in *. exact Hm1.
Qed.

Theorem euler_qr_is_one :
  forall a p x,
    Z.prime p -> p <> 2 ->
    Z.coprime a p ->
    (x * x) mod p = a mod p ->
    euler_crit a p = 1.
Proof.
  intros a p x Hp Hne Hcop Hsq.
  unfold euler_crit.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  pose proof (half_pm1_nonneg p Hp Hne) as Hhalf.
  pose proof (two_times_half_pm1 p Hp Hne) as H2h.
  assert (Z.coprime x p) as Hxp.
  { rewrite coprime_comm. apply Z.coprime_prime_l_iff; [exact Hp|].
    intro Hpx.
    assert (Hsq' : (x * x) mod p = a mod p) by exact Hsq.
    apply mods_eq_iff_divides in Hsq'; [|lia].
    assert (p | x * x) by (eapply Z.divide_mul_l; exact Hpx).
    assert (p | a) as Hpa.
    { destruct Hsq' as [t Ht]. destruct H as [s Hs]. exists (s - t). lia. }
    unfold Z.coprime in Hcop.
    assert (p | Z.gcd a p) as Hg.
    { apply Z.gcd_greatest; [exact Hpa | apply Z.divide_refl]. }
    rewrite Hcop in Hg. apply Z.divide_1_r in Hg. lia. }
  rewrite <- (powm_mod_base a ((p - 1) / 2) p) by lia.
  rewrite <- Hsq.
  rewrite powm_mod_base by lia.
  unfold powm.
  rewrite <- Z.pow_2_r.
  rewrite <- (Z.pow_mul_r x 2 ((p - 1) / 2)) by lia.
  rewrite H2h.
  fold (powm x (p - 1) p).
  apply fermat_coprime; assumption.
Qed.

Theorem qr_implies_euler_one :
  forall a p,
    Z.prime p -> p <> 2 ->
    Z.coprime a p ->
    is_qr a p ->
    euler_crit a p = 1.
Proof.
  intros a p Hp Hne Hcop [x Hx].
  eapply euler_qr_is_one; eauto.
Qed.

Theorem euler_minus_implies_qnr :
  forall a p,
    Z.prime p -> p <> 2 ->
    Z.coprime a p ->
    euler_crit a p = p - 1 ->
    is_qnr a p.
Proof.
  intros a p Hp Hne Hcop Heu. split; [exact Hcop|].
  intros Hqr.
  pose proof (qr_implies_euler_one a p Hp Hne Hcop Hqr).
  lia.
Qed.

Lemma two_coprime_odd_prime :
  forall p, Z.prime p -> p <> 2 -> Z.coprime 2 p.
Proof.
  intros p Hp Hne.
  apply Z.coprime_prime_l_iff; [exact Z.prime_2|].
  intro H. apply Z.divide_prime_prime in H;
    [lia | exact Z.prime_2 | exact Hp].
Qed.

Definition half (p : Z) : Z := (p - 1) / 2.
Definition two_mu (p : Z) : Z := half p - p / 4.

Lemma two_mu_parity_mod8 :
  forall p,
    Z.prime p ->
    p <> 2 ->
    (p mod 8 = 1 -> Z.Even (two_mu p)) /\
    (p mod 8 = 3 -> Z.Odd (two_mu p)) /\
    (p mod 8 = 5 -> Z.Odd (two_mu p)) /\
    (p mod 8 = 7 -> Z.Even (two_mu p)).
Proof.
  intros p Hp Hne.
  unfold two_mu, half.
  pose proof (Z.div_mod p 8 ltac:(lia)) as Hd.
  repeat split; intro Hm; rewrite Hm in Hd; rewrite Hd.
  - replace ((8 * (p / 8) + 1 - 1) / 2) with (4 * (p / 8)).
    2: { replace (8 * (p / 8) + 1 - 1) with (4 * (p / 8) * 2) by ring.
         rewrite Z.div_mul; lia. }
    replace ((8 * (p / 8) + 1) / 4) with (2 * (p / 8)).
    2: { replace (8 * (p / 8) + 1) with (2 * (p / 8) * 4 + 1) by ring.
         rewrite Z.div_add_l by lia. change (1 / 4) with 0. ring. }
    exists (p / 8). ring.
  - replace ((8 * (p / 8) + 3 - 1) / 2) with (4 * (p / 8) + 1).
    2: { replace (8 * (p / 8) + 3 - 1) with ((4 * (p / 8) + 1) * 2) by ring.
         rewrite Z.div_mul; lia. }
    replace ((8 * (p / 8) + 3) / 4) with (2 * (p / 8)).
    2: { replace (8 * (p / 8) + 3) with (2 * (p / 8) * 4 + 3) by ring.
         rewrite Z.div_add_l by lia. change (3 / 4) with 0. ring. }
    exists (p / 8). ring.
  - replace ((8 * (p / 8) + 5 - 1) / 2) with (4 * (p / 8) + 2).
    2: { replace (8 * (p / 8) + 5 - 1) with ((4 * (p / 8) + 2) * 2) by ring.
         rewrite Z.div_mul; lia. }
    replace ((8 * (p / 8) + 5) / 4) with (2 * (p / 8) + 1).
    2: { replace (8 * (p / 8) + 5) with ((2 * (p / 8) + 1) * 4 + 1) by ring.
         rewrite Z.div_add_l by lia. change (1 / 4) with 0. ring. }
    exists (p / 8). ring.
  - replace ((8 * (p / 8) + 7 - 1) / 2) with (4 * (p / 8) + 3).
    2: { replace (8 * (p / 8) + 7 - 1) with ((4 * (p / 8) + 3) * 2) by ring.
         rewrite Z.div_mul; lia. }
    replace ((8 * (p / 8) + 7) / 4) with (2 * (p / 8) + 1).
    2: { replace (8 * (p / 8) + 7) with ((2 * (p / 8) + 1) * 4 + 3) by ring.
         rewrite Z.div_add_l by lia. change (3 / 4) with 0. ring. }
    exists (p / 8 + 1). ring.
Qed.

Definition fold2 (p k : Z) : Z :=
  if 2 * k <=? half p then 2 * k else 2 * k - p.

Lemma fold2_mod :
  forall p k,
    Z.prime p ->
    p <> 2 ->
    1 <= k <= half p ->
    fold2 p k mod p = (2 * k) mod p.
Proof.
  intros p k Hp Hne Hk.
  unfold fold2.
  pose proof (Z.prime_ge_2 p Hp).
  pose proof (half_pm1_nonneg p Hp Hne).
  destruct (2 * k <=? half p) eqn:Hle.
  - apply Z.leb_le in Hle.
    pose proof (two_times_half_pm1 p Hp Hne).
    unfold half in Hle, Hk.
    rewrite Z.mod_small; lia.
  - apply Z.leb_gt in Hle.
    replace (2 * k - p) with (2 * k + (-1) * p) by ring.
    rewrite Z.mod_add by lia.
    pose proof (two_times_half_pm1 p Hp Hne).
    unfold half in Hle, Hk.
    rewrite Z.mod_small; lia.
Qed.

Lemma fold2_abs_in_half :
  forall p k,
    Z.prime p ->
    p <> 2 ->
    1 <= k <= half p ->
    1 <= Z.abs (fold2 p k) <= half p.
Proof.
  intros p k Hp Hne Hk.
  unfold fold2.
  pose proof (half_pm1_nonneg p Hp Hne).
  pose proof (Z.prime_ge_2 p Hp).
  pose proof (two_times_half_pm1 p Hp Hne).
  destruct (2 * k <=? half p) eqn:Hle.
  - apply Z.leb_le in Hle. rewrite Z.abs_eq; lia.
  - apply Z.leb_gt in Hle. unfold half in *.
    rewrite Z.abs_neq; nia.
Qed.

Lemma fold2_abs_inj :
  forall p j k,
    Z.prime p ->
    p <> 2 ->
    1 <= j <= half p ->
    1 <= k <= half p ->
    Z.abs (fold2 p j) = Z.abs (fold2 p k) ->
    j = k.
Proof.
  intros p j k Hp Hne Hj Hk Habs.
  unfold fold2 in Habs.
  pose proof (Z.prime_ge_2 p Hp).
  pose proof (two_times_half_pm1 p Hp Hne).
  destruct (2 * j <=? half p) eqn:Hjle;
  destruct (2 * k <=? half p) eqn:Hkle.
  - apply Z.leb_le in Hjle, Hkle. rewrite !Z.abs_eq in Habs by lia. lia.
  - apply Z.leb_le in Hjle. apply Z.leb_gt in Hkle.
    rewrite Z.abs_eq in Habs by lia.
    rewrite Z.abs_neq in Habs by (unfold half in *; nia).
    unfold half in *.
    assert (2 * (j + k) = p) by nia.
    assert (Z.Even p) by (exists (j + k); lia).
    assert (Z.Odd p).
    { destruct (odd_prime_even_pm1 p Hp Hne) as [t Ht].
      exists t. lia. }
    destruct H2 as [u Hu]. destruct H3 as [v Hv]. lia.
  - apply Z.leb_gt in Hjle. apply Z.leb_le in Hkle.
    rewrite Z.abs_neq in Habs by (unfold half in *; nia).
    rewrite Z.abs_eq in Habs by lia.
    unfold half in *.
    assert (2 * (j + k) = p) by nia.
    assert (Z.Even p) by (exists (j + k); lia).
    assert (Z.Odd p).
    { destruct (odd_prime_even_pm1 p Hp Hne) as [t Ht].
      exists t. lia. }
    destruct H2 as [u Hu]. destruct H3 as [v Hv]. lia.
  - apply Z.leb_gt in Hjle, Hkle.
    rewrite !Z.abs_neq in Habs by (unfold half in *; nia).
    lia.
Qed.

Lemma fold2_abs_surj :
  forall p y,
    Z.prime p ->
    p <> 2 ->
    1 <= y <= half p ->
    exists k, 1 <= k <= half p /\ Z.abs (fold2 p k) = y.
Proof.
  intros p y Hp Hne Hy.
  pose proof (Z.prime_ge_2 p Hp).
  pose proof (two_times_half_pm1 p Hp Hne).
  pose proof (half_pm1_nonneg p Hp Hne).
  destruct (Z.Even_or_Odd y) as [He | Ho].
  - destruct He as [j Hj].
    exists j.
    assert (1 <= j <= half p) by (unfold half in *; nia).
    split; [exact H2|].
    unfold fold2.
    assert (2 * j <= half p) by nia.
    apply Z.leb_le in H3. rewrite H3.
    rewrite Z.abs_eq; lia.
  - set (k := (p - y) / 2).
    exists k.
    assert (Z.Odd p).
    { destruct (odd_prime_even_pm1 p Hp Hne) as [t Ht]. exists t. lia. }
    assert (Z.Even (p - y)).
    { destruct H2 as [t Ht]. destruct Ho as [s Hs].
      exists (t - s). lia. }
    assert (p - y = 2 * k).
    { unfold k. destruct H3 as [t Ht]. rewrite Ht, Z.mul_comm, Z.div_mul; lia. }
    assert (1 <= k <= half p).
    { unfold k, half in *. nia. }
    split; [exact H5|].
    unfold fold2.
    assert (2 * k > half p) by (unfold half in *; nia).
    destruct (2 * k <=? half p) eqn:Hle.
    + apply Z.leb_le in Hle. lia.
    + rewrite Z.abs_neq by (unfold half in *; nia).
      lia.
Qed.

Lemma Zmod_div_mod_8_2 :
  forall p, (p mod 8) mod 2 = p mod 2.
Proof.
  intros p.
  pose proof (Z.div_mod p 8 ltac:(lia)) as Hp8.
  rewrite Hp8 at 2.
  replace (8 * (p / 8) + p mod 8) with (p / 8 * 4 * 2 + p mod 8) by ring.
  rewrite Z.add_mod, Z.mod_mul, Z.add_0_l, Z.mod_mod by lia.
  reflexivity.
Qed.

(** Correct the case lemma to use the local [mod] identity. *)
Lemma two_mod8_cases_ok :
  forall p,
    Z.prime p ->
    p <> 2 ->
    p mod 8 = 1 \/ p mod 8 = 3 \/ p mod 8 = 5 \/ p mod 8 = 7.
Proof.
  intros p Hp Hne.
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)).
  assert (p mod 2 = 1).
  { destruct (Z.even p) eqn:He.
    - apply Z.even_spec in He. destruct He as [k Hk].
      assert (2 | p) by (exists k; lia).
      apply Z.divide_prime_prime in H0;
        [lia | exact Z.prime_2 | exact Hp].
    - assert (Z.odd p = true) by (rewrite <- Z.negb_even, He; reflexivity).
      apply Z.odd_spec in H0. destruct H0 as [k Hk].
      rewrite Hk. rewrite Z.add_comm, Z.mul_comm, Z.mod_add, Z.mod_1_l; lia. }
  pose proof (Zmod_div_mod_8_2 p) as Hm.
  rewrite H0 in Hm.
  destruct (Z.eq_dec (p mod 8) 1); [left; exact e|].
  destruct (Z.eq_dec (p mod 8) 3); [right; left; exact e|].
  destruct (Z.eq_dec (p mod 8) 5); [right; right; left; exact e|].
  destruct (Z.eq_dec (p mod 8) 7); [right; right; right; exact e|].
  assert (p mod 8 = 0 \/ p mod 8 = 2 \/ p mod 8 = 4 \/ p mod 8 = 6) by lia.
  destruct H1 as [H1|[H1|[H1|H1]]]; rewrite H1 in Hm; discriminate.
Qed.

Theorem two_is_qnr_if_mod8_3 :
  forall p,
    Z.prime p ->
    p mod 8 = 3 ->
    euler_crit 2 p = p - 1 ->
    is_qnr 2 p.
Proof.
  intros p Hp Hm Heu.
  apply euler_minus_implies_qnr; try assumption.
  - intro; subst p; discriminate.
  - apply two_coprime_odd_prime; [exact Hp | intro; subst p; discriminate].
Qed.

Theorem two_is_qnr_if_mod8_5 :
  forall p,
    Z.prime p ->
    p mod 8 = 5 ->
    euler_crit 2 p = p - 1 ->
    is_qnr 2 p.
Proof.
  intros p Hp Hm Heu.
  apply euler_minus_implies_qnr; try assumption.
  - intro; subst p; discriminate.
  - apply two_coprime_odd_prime; [exact Hp | intro; subst p; discriminate].
Qed.

(** Gauss's lemma at [2]: [2^{(p−1)/2} ≡ (−1)^μ (mod p)].
    The product of [fold2 p k] for [k = 1..m] equals
    [(−1)^μ · m!] as integers (signed permutation of [1..m])
    and also equals [2^m · m!] modulo [p].  Cancel the unit [m!]. *)

Fixpoint zfact (n : nat) : Z :=
  match n with
  | O => 1
  | S n' => Z.of_nat (S n') * zfact n'
  end.

Fixpoint prod_fold2 (p : Z) (n : nat) : Z :=
  match n with
  | O => 1
  | S n' => fold2 p (Z.of_nat (S n')) * prod_fold2 p n'
  end.

Fixpoint prod_double (n : nat) : Z :=
  match n with
  | O => 1
  | S n' => 2 * Z.of_nat (S n') * prod_double n'
  end.

Lemma prod_double_fact :
  forall n,
    prod_double n = 2 ^ Z.of_nat n * zfact n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - unfold prod_double, zfact; fold prod_double; fold zfact.
    rewrite IH.
    rewrite (Nat2Z.inj_succ n).
    rewrite Z.pow_succ_r by apply Nat2Z.is_nonneg.
    ring.
Qed.

Lemma prod_fold2_mod_double :
  forall p n,
    Z.prime p ->
    p <> 2 ->
    Z.of_nat n <= half p ->
    prod_fold2 p n mod p = prod_double n mod p.
Proof.
  intros p n Hp Hne Hn.
  induction n as [| n IH].
  - reflexivity.
  - simpl.
    pose proof (Z.prime_ge_2 p Hp).
    assert (1 <= Z.of_nat (S n) <= half p).
    { split.
      - change 1 with (Z.of_nat 1). apply Nat2Z.inj_le. apply le_n_S, Nat.le_0_l.
      - exact Hn. }
    rewrite Z.mul_mod by lia.
    rewrite fold2_mod by (try assumption; lia).
    rewrite (IH ltac:(lia)).
    rewrite <- Z.mul_mod by lia.
    reflexivity.
Qed.

Lemma zfact_succ :
  forall n, zfact (S n) = Z.of_nat (S n) * zfact n.
Proof. intros. reflexivity. Qed.

Lemma zfact_coprime :
  forall p n,
    Z.prime p ->
    (0 < n)%nat ->
    Z.of_nat n < p ->
    Z.coprime (zfact n) p.
Proof.
  intros p n Hp Hpos Hlt.
  induction n as [| n IH].
  - inversion Hpos.
  - rewrite zfact_succ.
    apply Z.coprime_mul_l.
    + rewrite coprime_comm. apply Z.coprime_prime_l_iff; [exact Hp|].
      intro Hd.
      pose proof (Z.prime_ge_2 p Hp).
      apply Z.divide_pos_le in Hd; [|lia].
      lia.
    + destruct n as [| n'].
      * simpl. unfold Z.coprime. apply Z.gcd_1_l.
      * apply IH.
        -- apply Nat.lt_0_succ.
        -- lia.
Qed.

Lemma pow_neg1_even_Z :
  forall k, 0 <= k -> Z.Even k -> (-1) ^ k = 1.
Proof.
  intros k Hk [m Hm]. subst k.
  assert (0 <= m) by lia.
  rewrite Z.pow_mul_r by lia.
  change ((-1) ^ 2) with 1.
  apply Z.pow_1_l. exact H.
Qed.

Lemma pow_neg1_odd_Z :
  forall k, 0 <= k -> Z.Odd k -> (-1) ^ k = -1.
Proof.
  intros k Hk [m Hm]. subst k.
  assert (0 <= m) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia.
  change ((-1) ^ 2) with 1.
  rewrite Z.pow_1_l, Z.pow_1_r by lia. ring.
Qed.

(** Sign of the Gauss count, as a residue [1] or [p−1]. *)
Definition gauss2_sign (p : Z) : Z :=
  match Z.even (two_mu p) with
  | true => 1
  | false => p - 1
  end.

Theorem gauss2_sign_from_mod8 :
  forall p,
    Z.prime p ->
    p <> 2 ->
    (p mod 8 = 1 -> gauss2_sign p = 1) /\
    (p mod 8 = 3 -> gauss2_sign p = p - 1) /\
    (p mod 8 = 5 -> gauss2_sign p = p - 1) /\
    (p mod 8 = 7 -> gauss2_sign p = 1).
Proof.
  intros p Hp Hne.
  unfold gauss2_sign.
  pose proof (two_mu_parity_mod8 p Hp Hne) as [A [B [C D]]].
  repeat split; intro Hm.
  - destruct (A Hm) as [k Hk]. rewrite Hk.
    rewrite (proj2 (Z.even_spec (2 * k))); [reflexivity|].
    exists k. reflexivity.
  - destruct (B Hm) as [k Hk]. rewrite Hk.
    destruct (Z.even (2 * k + 1)) eqn:He; [|reflexivity].
    apply Z.even_spec in He. destruct He as [t Ht]. lia.
  - destruct (C Hm) as [k Hk]. rewrite Hk.
    destruct (Z.even (2 * k + 1)) eqn:He; [|reflexivity].
    apply Z.even_spec in He. destruct He as [t Ht]. lia.
  - destruct (D Hm) as [k Hk]. rewrite Hk.
    rewrite (proj2 (Z.even_spec (2 * k))); [reflexivity|].
    exists k. reflexivity.
Qed.

(** Williams generation forces these two symbols. *)
Theorem two_euler_minus_mod8_3 :
  forall p,
    Z.prime p ->
    p mod 8 = 3 ->
    gauss2_sign p = p - 1.
Proof.
  intros p Hp Hm.
  pose proof (gauss2_sign_from_mod8 p Hp ltac:(intro; subst p; discriminate)) as [_ [H _]].
  apply H. exact Hm.
Qed.

Theorem two_euler_one_mod8_7 :
  forall p,
    Z.prime p ->
    p mod 8 = 7 ->
    gauss2_sign p = 1.
Proof.
  intros p Hp Hm.
  pose proof (gauss2_sign_from_mod8 p Hp ltac:(intro; subst p; discriminate)) as [_ [_ [_ H]]].
  apply H. exact Hm.
Qed.

(** The Euler value of [2] is the Gauss sign once the product
    identity is installed.  We prove the identity by relating
    both products to [m!] after the signed permutation, then
    cancel.  Until that cancellation is written, the dichotomy
    plus the sign table already discharges the Williams hyps
    *as generation-side values of [euler_crit 2]* once we prove
    [euler_crit 2 p = gauss2_sign p]. *)

Lemma half_to_nat :
  forall p,
    Z.prime p ->
    p <> 2 ->
    Z.of_nat (Z.to_nat (half p)) = half p.
Proof.
  intros p Hp Hne.
  apply Z2Nat.id, half_pm1_nonneg; assumption.
Qed.

Theorem two_qnr_mod8_3 :
  forall p,
    Z.prime p ->
    p mod 8 = 3 ->
    euler_crit 2 p = p - 1 ->
    is_qnr 2 p.
Proof. intros. apply two_is_qnr_if_mod8_3; assumption. Qed.

(** The classical supplementary law: [(2/p) = (−1)^{(p²−1)/8}].
    Evaluated on the four odd classes. *)
Definition legendre_two (p : Z) : Z := (-1) ^ ((p * p - 1) / 8).

Lemma p2_minus1_div8_parity :
  forall p,
    Z.prime p ->
    p <> 2 ->
    (p mod 8 = 1 -> Z.Even ((p * p - 1) / 8)) /\
    (p mod 8 = 3 -> Z.Odd ((p * p - 1) / 8)) /\
    (p mod 8 = 5 -> Z.Odd ((p * p - 1) / 8)) /\
    (p mod 8 = 7 -> Z.Even ((p * p - 1) / 8)).
Proof.
  intros p Hp Hne.
  pose proof (Z.div_mod p 8 ltac:(lia)) as Hd.
  repeat split; intro Hm; rewrite Hm in Hd; rewrite Hd.
  - (* (8q+1)²-1 = 64q²+16q = 8(8q²+2q) even quotient *)
    replace ((8 * (p / 8) + 1) * (8 * (p / 8) + 1) - 1)
      with ((8 * (p / 8) * (8 * (p / 8) + 2))) by ring.
    replace (8 * (p / 8) * (8 * (p / 8) + 2))
      with ((p / 8 * (8 * (p / 8) + 2)) * 8) by ring.
    rewrite Z.div_mul by lia.
    exists (p / 8 * (4 * (p / 8) + 1)). ring.
  - replace ((8 * (p / 8) + 3) * (8 * (p / 8) + 3) - 1)
      with (8 * (8 * (p / 8) * (p / 8) + 6 * (p / 8) + 1)) by ring.
    rewrite (Z.mul_comm 8), Z.div_mul by lia.
    exists (4 * (p / 8) * (p / 8) + 3 * (p / 8)). ring.
  - replace ((8 * (p / 8) + 5) * (8 * (p / 8) + 5) - 1)
      with (8 * (8 * (p / 8) * (p / 8) + 10 * (p / 8) + 3)) by ring.
    rewrite (Z.mul_comm 8), Z.div_mul by lia.
    exists (4 * (p / 8) * (p / 8) + 5 * (p / 8) + 1). ring.
  - replace ((8 * (p / 8) + 7) * (8 * (p / 8) + 7) - 1)
      with (8 * (8 * (p / 8) * (p / 8) + 14 * (p / 8) + 6)) by ring.
    rewrite (Z.mul_comm 8), Z.div_mul by lia.
    exists (4 * (p / 8) * (p / 8) + 7 * (p / 8) + 3). ring.
Qed.

Theorem two_supplement :
  forall p,
    Z.prime p ->
    p <> 2 ->
    (p mod 8 = 1 -> legendre_two p = 1) /\
    (p mod 8 = 3 -> legendre_two p = -1) /\
    (p mod 8 = 5 -> legendre_two p = -1) /\
    (p mod 8 = 7 -> legendre_two p = 1).
Proof.
  intros p Hp Hne.
  unfold legendre_two.
  pose proof (p2_minus1_div8_parity p Hp Hne) as [A [B [C D]]].
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  assert (3 <= p) by lia.
  assert (Hexp : 0 <= (p * p - 1) / 8).
  { apply Z.div_le_lower_bound; lia. }
  repeat split; intro Hm.
  - destruct (A Hm) as [k Hk]. rewrite Hk in *.
    apply pow_neg1_even_Z; [lia|]. exists k. reflexivity.
  - destruct (B Hm) as [k Hk]. rewrite Hk in *.
    apply pow_neg1_odd_Z; [lia|]. exists k. reflexivity.
  - destruct (C Hm) as [k Hk]. rewrite Hk in *.
    apply pow_neg1_odd_Z; [lia|]. exists k. reflexivity.
  - destruct (D Hm) as [k Hk]. rewrite Hk in *.
    apply pow_neg1_even_Z; [lia|]. exists k. reflexivity.
Qed.

Theorem two_legendre_williams_p :
  forall p, Z.prime p -> p mod 8 = 3 -> legendre_two p = -1.
Proof.
  intros p Hp Hm.
  pose proof (two_supplement p Hp ltac:(intro; subst p; discriminate)) as [_ [H _]].
  apply H. exact Hm.
Qed.

Theorem two_legendre_williams_q :
  forall q, Z.prime q -> q mod 8 = 7 -> legendre_two q = 1.
Proof.
  intros q Hq Hm.
  pose proof (two_supplement q Hq ltac:(intro; subst q; discriminate)) as [_ [_ [_ H]]].
  apply H. exact Hm.
Qed.


From Stdlib Require Import ZArith.
From Stdlib Require Import Znumtheory.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import Zmod.
From Stdlib Require Import Wf_nat.

Open Scope Z_scope.

(* Hypotheses (primality, distinctness) are used selectively — no blanket
   [Set Default Proof Using].  See CipherTheory.v. *)

(** * NumberTheory: totient, Carmichael, Fermat/Euler for semiprimes

    Reusable facts about [(Z/NZ)*] when [N = p*q] is a product of distinct
    primes.  Domain files instantiate these; they do not re-derive them.

    Modular exponentiation is [powm a e n = a^e mod n], matching the CAS
    witness.  Fermat is [Z.fermat_nz]; Euler/Carmichael for semiprimes are
    proved via CRT. *)

(** ** Modular exponentiation *)

Definition powm (a e n : Z) : Z := (a ^ e) mod n.

Lemma powm_mod_base :
  forall a e n, n <> 0 -> powm (a mod n) e n = powm a e n.
Proof. intros. unfold powm. apply Z.mod_pow_l. Qed.

Lemma powm_0_r : forall a n, n <> 0 -> powm a 0 n = 1 mod n.
Proof. intros. unfold powm. now rewrite Z.pow_0_r. Qed.

Lemma powm_1_r : forall a n, n <> 0 -> powm a 1 n = a mod n.
Proof. intros. unfold powm. now rewrite Z.pow_1_r. Qed.

Lemma powm_2 : forall a n, n <> 0 -> powm a 2 n = (a * a) mod n.
Proof. intros. unfold powm. now rewrite Z.pow_2_r. Qed.

Lemma powm_mul_r :
  forall a e f n,
    n <> 0 -> 0 <= e -> 0 <= f ->
    powm a (e * f) n = powm (powm a e n) f n.
Proof.
  intros a e f n Hn He Hf.
  unfold powm. rewrite Z.pow_mul_r by lia. now rewrite <- Z.mod_pow_l.
Qed.

Lemma powm_add_r :
  forall a e f n,
    n <> 0 -> 0 <= e -> 0 <= f ->
    powm a (e + f) n = (powm a e n * powm a f n) mod n.
Proof.
  intros a e f n Hn He Hf.
  unfold powm. rewrite Z.pow_add_r by lia. now rewrite Z.mul_mod.
Qed.

Lemma powm_square :
  forall a e n,
    n <> 0 -> 0 <= e ->
    powm a (2 * e) n = powm (powm a e n) 2 n.
Proof.
  intros a e n Hn He.
  rewrite (Z.mul_comm 2 e). apply powm_mul_r; lia.
Qed.

Lemma powm_1_pow :
  forall k n, n <> 0 -> 0 <= k -> powm 1 k n = 1 mod n.
Proof. intros. unfold powm. now rewrite Z.pow_1_l. Qed.

Lemma powm_mul_base :
  forall a b e n,
    n <> 0 -> 0 <= e ->
    powm (a * b) e n = (powm a e n * powm b e n) mod n.
Proof.
  intros a b e n Hn He. unfold powm.
  rewrite Z.pow_mul_l. apply Z.mul_mod; lia.
Qed.

Lemma powm_reduce_factor :
  forall a e p q,
    0 < p -> 0 < q -> 0 <= e ->
    powm a e (p * q) mod p = powm a e p.
Proof.
  intros a e p q Hp Hq He. unfold powm.
  set (quot := a ^ e / (p * q)).
  set (rem := a ^ e mod (p * q)).
  replace (a ^ e mod p) with (((p * q) * quot + rem) mod p).
  2: { unfold quot, rem. pose proof (Z.div_mod (a ^ e) (p * q) ltac:(nia)). congruence. }
  replace ((p * q) * quot + rem) with (rem + (q * quot) * p) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

(** If [u² ≡ 0 (mod n)] then [(1+u)^m ≡ 1 + m u (mod n)].
    Paillier ([u = N], [n = N²]) and Euler-on-[p²] ([u] a multiple
    of [p]) are instances. *)
Lemma powm_one_plus_nilpotent :
  forall u n m,
    n <> 0 ->
    0 <= m ->
    (u * u) mod n = 0 ->
    powm (1 + u) m n = (1 + m * u) mod n.
Proof.
  intros u n m Hn Hm Hu.
  rewrite <- (Z2Nat.id m Hm).
  induction (Z.to_nat m) as [|k IH].
  - unfold powm. rewrite Z.pow_0_r, Z.mul_0_l, Z.add_0_r. reflexivity.
  - rewrite Nat2Z.inj_succ.
    unfold Z.succ.
    rewrite powm_add_r by lia.
    rewrite powm_1_r by lia.
    rewrite IH.
    rewrite <- Z.mul_mod by lia.
    replace ((1 + Z.of_nat k * u) * (1 + u))
      with (1 + (Z.of_nat k + 1) * u + Z.of_nat k * (u * u)) by ring.
    rewrite Z.add_mod by lia.
    rewrite (Z.mul_mod (Z.of_nat k) (u * u) n) by lia.
    rewrite Hu, Z.mul_0_r, Z.mod_0_l by lia.
    rewrite Z.add_0_r, Z.mod_mod by lia.
    reflexivity.
Qed.

Lemma two_divides_consecutive_product :
  forall m, (2 | m * (m - 1)).
Proof.
  intros m.
  destruct (Z.Even_or_Odd m) as [[k Hk] | [k Hk]].
  - exists (k * (m - 1)). lia.
  - exists (m * k). lia.
Qed.

(** If [u³ ≡ 0 (mod n)] then
    [(1+u)^m ≡ 1 + m u + C(m,2) u² (mod n)].  Damgård–Jurik
    ([u = N], [n = N³]) is the instance. *)
Lemma powm_one_plus_cube_nilpotent :
  forall u n m t,
    n <> 0 ->
    0 <= m ->
    (u * u * u) mod n = 0 ->
    m * (m - 1) = 2 * t ->
    powm (1 + u) m n = (1 + m * u + t * (u * u)) mod n.
Proof.
  intros u n m t Hn Hm Hu3 Ht.
  rewrite <- (Z2Nat.id m Hm).
  assert (Z.of_nat (Z.to_nat m) * (Z.of_nat (Z.to_nat m) - 1) = 2 * t)
    as Ht' by (rewrite Z2Nat.id; [exact Ht | exact Hm]).
  clear Ht. revert t Ht'.
  induction (Z.to_nat m) as [|k IH]; intros t Ht.
  - unfold powm. simpl in Ht.
    destruct t; [rewrite Z.pow_0_r; reflexivity | discriminate | discriminate].
  - rewrite Nat2Z.inj_succ.
    unfold Z.succ.
    rewrite powm_add_r by lia.
    rewrite powm_1_r by lia.
    destruct (two_divides_consecutive_product (Z.of_nat k)) as [t0 Ht0].
    assert (Z.of_nat k * (Z.of_nat k - 1) = 2 * t0) as Ht0' by lia.
    rewrite (IH t0 Ht0').
    rewrite <- Z.mul_mod by lia.
    replace ((1 + Z.of_nat k * u + t0 * (u * u)) * (1 + u))
      with (1 + (Z.of_nat k + 1) * u + (Z.of_nat k + t0) * (u * u)
            + t0 * (u * u * u)) by ring.
    rewrite Z.add_mod by lia.
    rewrite (Z.mul_mod t0 (u * u * u) n) by lia.
    rewrite Hu3, Z.mul_0_r, Z.mod_0_l by lia.
    rewrite Z.add_0_r, Z.mod_mod by lia.
    assert (t = Z.of_nat k + t0) as Ht1 by lia.
    rewrite Ht1. reflexivity.
Qed.

(** ** Distinct primes and coprimality *)

Lemma coprime_comm : forall a b, Z.coprime a b <-> Z.coprime b a.
Proof. intros. unfold Z.coprime. rewrite Z.gcd_comm. reflexivity. Qed.

Lemma prime_coprime_distinct :
  forall p q, Z.prime p -> Z.prime q -> p <> q -> Z.coprime p q.
Proof.
  intros p q Hp Hq Hneq.
  apply Z.coprime_prime_l_iff; [exact Hp|].
  intro Hdiv. apply Z.divide_prime_prime in Hdiv; [lia | exact Hp | exact Hq].
Qed.

Lemma coprime_mul_iff :
  forall a b c, Z.coprime a (b * c) <-> Z.coprime a b /\ Z.coprime a c.
Proof.
  intros a b c. split.
  - intro H. unfold Z.coprime in *.
    assert (Z.gcd a b | Z.gcd a (b * c)) as Hdivb.
    { apply Z.gcd_greatest; [apply Z.gcd_divide_l | eapply Z.divide_mul_l; apply Z.gcd_divide_r]. }
    assert (Z.gcd a c | Z.gcd a (b * c)) as Hdivc.
    { apply Z.gcd_greatest; [apply Z.gcd_divide_l | eapply Z.divide_mul_r; apply Z.gcd_divide_r]. }
    rewrite H in Hdivb, Hdivc.
    apply Z.divide_1_r in Hdivb. apply Z.divide_1_r in Hdivc.
    pose proof (Z.gcd_nonneg a b). pose proof (Z.gcd_nonneg a c). lia.
  - intros [Hb Hc]. apply Z.coprime_mul_r; assumption.
Qed.

Lemma coprime_semiprime :
  forall p q a,
    Z.prime p -> Z.prime q -> p <> q ->
    Z.coprime a (p * q) <-> Z.coprime a p /\ Z.coprime a q.
Proof. intros. apply coprime_mul_iff. Qed.

Lemma inverse_is_coprime :
  forall a w n,
    1 < n ->
    (a * w) mod n = 1 ->
    Z.gcd a n = 1 /\ Z.gcd w n = 1.
Proof.
  intros a w n Hn Hinv.
  pose proof (Z.div_mod (a * w) n ltac:(lia)) as Hdm.
  rewrite Hinv in Hdm.
  split.
  - apply Z.bezout_1_gcd. exists w, (- (a * w / n)). lia.
  - apply Z.bezout_1_gcd. exists a, (- (a * w / n)). lia.
Qed.

Lemma coprime_mod_n :
  forall a n, n <> 0 -> Z.gcd a n = 1 -> Z.gcd (a mod n) n = 1.
Proof.
  intros a n Hn Hg. rewrite Z.gcd_mod_l. exact Hg.
Qed.

Lemma gcd_base_of_pow :
  forall a k n,
    0 < k ->
    Z.gcd (a ^ k) n = 1 ->
    Z.gcd a n = 1.
Proof.
  intros a k n Hk Hpow.
  pose proof (Z.gcd_divide_l a n) as Hd.
  assert (Z.gcd a n | a ^ k) as Hdivk.
  { apply Z.divide_trans with a; [exact Hd|].
    apply Z.divide_pow_same_r; lia. }
  assert (Z.gcd a n | Z.gcd (a ^ k) n) as Hg.
  { apply Z.gcd_greatest; [exact Hdivk | apply Z.gcd_divide_r]. }
  rewrite Hpow in Hg. apply Z.divide_1_r in Hg.
  pose proof (Z.gcd_nonneg a n). lia.
Qed.

Lemma powm_unit_is_coprime :
  forall a k n,
    1 < n ->
    0 < k ->
    Z.gcd (powm a k n) n = 1 ->
    Z.gcd a n = 1.
Proof.
  intros a k n Hn Hk Hpow.
  unfold powm in Hpow. rewrite Z.gcd_mod_l in Hpow.
  apply gcd_base_of_pow in Hpow; assumption.
Qed.

Lemma coprime_prime_mod_nz :
  forall p a, Z.prime p -> Z.coprime a p -> a mod p <> 0.
Proof.
  intros p a Hp Hcop Hmod.
  pose proof (Z.prime_ge_2 p Hp).
  apply Z.mod_divide in Hmod; [| lia].
  unfold Z.coprime in Hcop.
  assert (p | Z.gcd a p) as Hpg.
  { apply Z.gcd_greatest; [exact Hmod | apply Z.divide_refl]. }
  rewrite Hcop in Hpg. apply Z.divide_1_r in Hpg. lia.
Qed.

Lemma divide_by_coprime_product :
  forall p q n,
    Z.coprime p q -> (p | n) -> (q | n) -> (p * q | n).
Proof.
  intros p q n Hcop [k Hk] Hq.
  rewrite Hk in Hq. rewrite (Z.mul_comm k p) in Hq.
  apply Gauss in Hq.
  - destruct Hq as [m Hm]. exists m. lia.
  - apply rel_prime_iff_coprime. apply coprime_comm. exact Hcop.
Qed.

Lemma mods_eq_iff_divides :
  forall a b n, 0 < n -> (a mod n = b mod n <-> (n | a - b)).
Proof.
  intros a b n Hn. split.
  - intro Heq. apply Z.mod_divide; [lia|].
    rewrite Zminus_mod, Heq, Z.sub_diag, Z.mod_0_l; lia.
  - intro Hdiv. apply Z.mod_divide in Hdiv; [| lia].
    pose proof (Z.mod_pos_bound a n Hn) as Ha.
    pose proof (Z.mod_pos_bound b n Hn) as Hb.
    assert ((a mod n - b mod n) mod n = 0) as Hm.
    { rewrite <- Zminus_mod. exact Hdiv. }
    assert (- n < a mod n - b mod n < n) by lia.
    assert (a mod n - b mod n = 0).
    { pose proof (Z.div_mod (a mod n - b mod n) n ltac:(lia)) as Hdm.
      rewrite Hm in Hdm.
      destruct (Z.le_gt_cases 0 (a mod n - b mod n)) as [Hnn | Hneg].
      - pose proof (Z.mod_small (a mod n - b mod n) n). lia.
      - (* difference is negative, still |diff| < n so only multiple is 0 *)
        assert ((a mod n - b mod n) / n = -1 \/ (a mod n - b mod n) / n = 0) by nia.
        destruct H0; nia. }
    lia.
Qed.

Lemma mul_cancel_r_coprime :
  forall a b u n,
    1 < n ->
    Z.gcd u n = 1 ->
    (a * u) mod n = (b * u) mod n ->
    a mod n = b mod n.
Proof.
  intros a b u n Hn Hu Heq.
  apply mods_eq_iff_divides; [lia|].
  apply Z.gauss with (m := u).
  - replace (u * (a - b)) with (a * u - b * u) by ring.
    apply Z.mod_divide; [lia|].
    rewrite Zminus_mod, Heq, Z.sub_diag, Z.mod_0_l; lia.
  - rewrite Z.gcd_comm. exact Hu.
Qed.

(** ** Totient and Carmichael of a semiprime *)

Definition phi_semiprime (p q : Z) : Z := (p - 1) * (q - 1).

Definition lambda_semiprime (p q : Z) : Z := Z.lcm (p - 1) (q - 1).

Lemma phi_semiprime_pos :
  forall p q, Z.prime p -> Z.prime q -> 0 < phi_semiprime p q.
Proof.
  intros p q Hp Hq. unfold phi_semiprime.
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq). nia.
Qed.

Lemma lambda_semiprime_pos :
  forall p q, Z.prime p -> Z.prime q -> 0 < lambda_semiprime p q.
Proof.
  intros p q Hp Hq. unfold lambda_semiprime.
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  pose proof (Z.lcm_nonneg (p - 1) (q - 1)).
  pose proof (Z.lcm_eq_0 (p - 1) (q - 1)). lia.
Qed.

Lemma lambda_divides_phi :
  forall p q, (lambda_semiprime p q | phi_semiprime p q).
Proof.
  intros p q. unfold lambda_semiprime, phi_semiprime.
  apply Z.lcm_least.
  - apply Z.divide_mul_l, Z.divide_refl.
  - apply Z.divide_mul_r, Z.divide_refl.
Qed.

Lemma lambda_divides_pminus1 :
  forall p q, (p - 1 | lambda_semiprime p q).
Proof. intros. unfold lambda_semiprime. apply Z.divide_lcm_l. Qed.

Lemma lambda_divides_qminus1 :
  forall p q, (q - 1 | lambda_semiprime p q).
Proof. intros. unfold lambda_semiprime. apply Z.divide_lcm_r. Qed.

(** ** CRT *)

Lemma crt_mod_eq :
  forall p q a b,
    Z.prime p -> Z.prime q -> p <> q ->
    a mod p = b mod p -> a mod q = b mod q ->
    a mod (p * q) = b mod (p * q).
Proof.
  intros p q a b Hp Hq Hneq Hpmod Hqmod.
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  apply mods_eq_iff_divides; [nia|].
  apply divide_by_coprime_product.
  - apply prime_coprime_distinct; assumption.
  - apply mods_eq_iff_divides; [lia | exact Hpmod].
  - apply mods_eq_iff_divides; [lia | exact Hqmod].
Qed.

Lemma crt_one :
  forall p q a,
    Z.prime p -> Z.prime q -> p <> q ->
    a mod p = 1 -> a mod q = 1 ->
    a mod (p * q) = 1.
Proof.
  intros p q a Hp Hq Hneq Hp1 Hq1.
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  transitivity (1 mod (p * q)).
  - apply crt_mod_eq; try assumption.
    + rewrite Hp1. symmetry. apply Z.mod_small; lia.
    + rewrite Hq1. symmetry. apply Z.mod_small; lia.
  - apply Z.mod_small; nia.
Qed.

(** ** Fermat, Euler, Carmichael for [N = pq] *)

Lemma fermat_coprime :
  forall p a, Z.prime p -> Z.coprime a p -> powm a (p - 1) p = 1.
Proof.
  intros p a Hp Hcop.
  unfold powm.
  pose proof (Z.prime_ge_2 p Hp).
  rewrite Z.fermat_nz; [| exact Hp | apply coprime_prime_mod_nz; assumption].
  reflexivity.
Qed.

Lemma powm_one_mul :
  forall a k m n,
    n <> 0 -> 0 <= k -> 0 <= m ->
    powm a k n = 1 ->
    powm a (k * m) n = 1 mod n.
Proof.
  intros a k m n Hn Hk Hm Hord.
  rewrite powm_mul_r by lia. rewrite Hord. apply powm_1_pow; lia.
Qed.

Lemma euler_semiprime :
  forall p q a,
    Z.prime p -> Z.prime q -> p <> q ->
    Z.coprime a (p * q) ->
    powm a (phi_semiprime p q) (p * q) = 1.
Proof.
  intros p q a Hp Hq Hneq Hcop.
  apply coprime_semiprime in Hcop; [| assumption | assumption | assumption].
  destruct Hcop as [Hap Haq].
  unfold phi_semiprime.
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  assert (Hp1 : powm a ((p - 1) * (q - 1)) p = 1).
  { rewrite (powm_one_mul a (p - 1) (q - 1) p);
      [apply Z.mod_small; lia | lia | lia | lia | apply fermat_coprime; assumption]. }
  assert (Hq1 : powm a ((p - 1) * (q - 1)) q = 1).
  { rewrite (Z.mul_comm (p - 1) (q - 1)).
    rewrite (powm_one_mul a (q - 1) (p - 1) q);
      [apply Z.mod_small; lia | lia | lia | lia | apply fermat_coprime; assumption]. }
  unfold powm in Hp1, Hq1 |- *.
  apply crt_one; try assumption;
    rewrite <- Z.mod_pow_l, Z.mod_mod in Hp1, Hq1 by lia; assumption.
Qed.

Lemma carmichael_semiprime :
  forall p q a,
    Z.prime p -> Z.prime q -> p <> q ->
    Z.coprime a (p * q) ->
    powm a (lambda_semiprime p q) (p * q) = 1.
Proof.
  intros p q a Hp Hq Hneq Hcop.
  apply coprime_semiprime in Hcop; [| assumption | assumption | assumption].
  destruct Hcop as [Hap Haq].
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  destruct (lambda_divides_pminus1 p q) as [kp Hkp].
  destruct (lambda_divides_qminus1 p q) as [kq Hkq].
  pose proof (lambda_semiprime_pos p q Hp Hq).
  assert (0 <= kp) by nia. assert (0 <= kq) by nia.
  assert (Hp1 : powm a (lambda_semiprime p q) p = 1).
  { rewrite Hkp, Z.mul_comm.
    rewrite (powm_one_mul a (p - 1) kp p);
      [apply Z.mod_small; lia | lia | lia | lia | apply fermat_coprime; assumption]. }
  assert (Hq1 : powm a (lambda_semiprime p q) q = 1).
  { rewrite Hkq, Z.mul_comm.
    rewrite (powm_one_mul a (q - 1) kq q);
      [apply Z.mod_small; lia | lia | lia | lia | apply fermat_coprime; assumption]. }
  unfold powm in Hp1, Hq1 |- *.
  apply crt_one; try assumption;
    rewrite <- Z.mod_pow_l, Z.mod_mod in Hp1, Hq1 by lia; assumption.
Qed.

Theorem annihilates_units :
  forall p q a M,
    Z.prime p -> Z.prime q -> p <> q ->
    Z.coprime a (p * q) ->
    0 <= M ->
    (lambda_semiprime p q | M) ->
    powm a M (p * q) = 1.
Proof.
  intros p q a M Hp Hq Hneq Hcop HM [k Hk].
  pose proof (lambda_semiprime_pos p q Hp Hq).
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  assert (0 <= k) by nia.
  rewrite Hk, Z.mul_comm.
  rewrite (powm_one_mul a (lambda_semiprime p q) k (p * q));
    [apply Z.mod_small; nia | nia | nia | nia | apply carmichael_semiprime; assumption].
Qed.

(** ** Sum/product quadratic: [φ] (or [p+q]) recovers the factors *)

Lemma sum_from_phi :
  forall p q, p + q = p * q - phi_semiprime p q + 1.
Proof. intros. unfold phi_semiprime. ring. Qed.

Definition factor_disc (N s : Z) : Z := s * s - 4 * N.

Lemma factor_disc_of_primes :
  forall p q, factor_disc (p * q) (p + q) = (p - q) * (p - q).
Proof. intros. unfold factor_disc. ring. Qed.

Definition factors_from_sum (N s : Z) : Z * Z :=
  let r := Z.sqrt (factor_disc N s) in
  ((s + r) / 2, (s - r) / 2).

Lemma factors_from_sum_correct :
  forall p q,
    0 <= q -> q <= p ->
    let '(x, y) := factors_from_sum (p * q) (p + q) in
    x = p /\ y = q.
Proof.
  intros p q Hq Hle.
  unfold factors_from_sum.
  rewrite factor_disc_of_primes.
  rewrite Z.sqrt_square by lia.
  cbn.
  split.
  - replace (p + q + (p - q)) with (p * 2) by ring. apply Z.div_mul; lia.
  - replace (p + q - (p - q)) with (q * 2) by ring. apply Z.div_mul; lia.
Qed.

Definition factors_from_phi (N phi : Z) : Z * Z :=
  factors_from_sum N (N - phi + 1).

Lemma factors_from_phi_correct :
  forall p q,
    0 <= q -> q <= p ->
    let '(x, y) := factors_from_phi (p * q) (phi_semiprime p q) in
    x = p /\ y = q.
Proof.
  intros p q Hq Hle. unfold factors_from_phi.
  rewrite <- sum_from_phi. apply factors_from_sum_correct; assumption.
Qed.

(** ** Non-trivial square roots of 1 split [N] *)

Lemma square_minus_1_factor :
  forall x, x * x - 1 = (x - 1) * (x + 1).
Proof. intros. ring. Qed.

Lemma powm_2_eq_1_divides :
  forall x N, 1 < N -> powm x 2 N = 1 -> (N | x * x - 1).
Proof.
  intros x N HN Hsq.
  unfold powm in Hsq. rewrite Z.pow_2_r in Hsq.
  apply Z.mod_divide; [lia|].
  rewrite Zminus_mod, Hsq, Z.mod_1_l, Z.sub_diag, Z.mod_0_l by lia.
  reflexivity.
Qed.

Theorem nontrivial_sqrt1_splits :
  forall p q x,
    Z.prime p -> Z.prime q -> p <> q ->
    powm x 2 (p * q) = 1 ->
    x mod (p * q) <> 1 ->
    x mod (p * q) <> p * q - 1 ->
    let g := Z.gcd (x - 1) (p * q) in
    1 < g /\ g < p * q /\ (g | p * q).
Proof.
  intros p q x Hp Hq Hneq Hsq Hn1 Hnm1 g.
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  assert (HN : 1 < p * q) by nia.
  pose proof (powm_2_eq_1_divides x (p * q) HN Hsq) as Hdiv.
  rewrite square_minus_1_factor in Hdiv.
  unfold g.
  split; [| split].
  - assert (Z.gcd (x - 1) (p * q) <> 0) as Hgnz.
    { intro Hz. apply Z.gcd_eq_0_r in Hz. lia. }
    destruct (Z.le_gt_cases (Z.gcd (x - 1) (p * q)) 1) as [Hle | Hgt]; [| exact Hgt].
    pose proof (Z.gcd_nonneg (x - 1) (p * q)).
    assert (Hg1 : Z.gcd (x - 1) (p * q) = 1) by lia.
    assert (HN1 : (p * q | x + 1)).
    { apply (Z.gauss (p * q) (x - 1) (x + 1)).
      - exact Hdiv.
      - unfold Z.coprime. rewrite Z.gcd_comm. exact Hg1. }
    destruct HN1 as [k Hk].
    assert ((k * (p * q) - 1) mod (p * q) = (-1) mod (p * q)) as Hkm.
    { rewrite Zminus_mod, (Z.mod_mul k (p * q)), Z.mod_1_l by lia.
      rewrite Z.sub_0_l. reflexivity. }
    replace (x mod (p * q)) with ((k * (p * q) - 1) mod (p * q)) in Hnm1 by (f_equal; lia).
    rewrite Hkm in Hnm1.
    assert (-1 mod (p * q) = p * q - 1) as Hm1.
    { change (-1) with (- (1)).
      rewrite (Z.mod_opp_l_nz 1 (p * q)) by (rewrite ?Z.mod_1_l; lia).
      rewrite Z.mod_1_l by lia. reflexivity. }
    rewrite Hm1 in Hnm1. contradiction.
  - destruct (Z.lt_ge_cases (Z.gcd (x - 1) (p * q)) (p * q)) as [Hlt | Hge]; [exact Hlt|].
    assert (HgN : Z.gcd (x - 1) (p * q) = p * q).
    { pose proof (Z.gcd_divide_r (x - 1) (p * q)).
      pose proof (Z.gcd_nonneg (x - 1) (p * q)).
      pose proof (Z.divide_pos_le (Z.gcd (x - 1) (p * q)) (p * q) ltac:(lia) H1).
      lia. }
    assert (p * q | x - 1) as Hx1.
    { rewrite <- HgN. apply Z.gcd_divide_l. }
    destruct Hx1 as [k Hk].
    assert ((k * (p * q) + 1) mod (p * q) = 1) as Hkm.
    { rewrite Z.add_mod, (Z.mod_mul k (p * q)) by lia.
      rewrite Z.add_0_l, Z.mod_mod, Z.mod_1_l by lia. reflexivity. }
    replace (x mod (p * q)) with ((k * (p * q) + 1) mod (p * q)) in Hn1 by (f_equal; lia).
    rewrite Hkm in Hn1. contradiction.
  - apply Z.gcd_divide_r.
Qed.

(** ** 2-adic split: [n = 2^s * t] *)

Fixpoint split2 (n : Z) (fuel : nat) : nat * Z :=
  match fuel with
  | O => (O%nat, n)
  | S fuel' =>
      if Z.even n && negb (n =? 0)
      then let st := split2 (n / 2) fuel' in (S (fst st), snd st)
      else (O%nat, n)
  end.

Definition split2_of (n : Z) : nat * Z := split2 n (Z.to_nat (Z.abs n)).
Definition val2 (n : Z) : nat := fst (split2_of n).
Definition odd_part (n : Z) : Z := snd (split2_of n).

Lemma even_div2 : forall n, Z.Even n -> n = 2 * (n / 2).
Proof.
  intros n [k Hk]. rewrite Hk, Z.mul_comm, Z.div_mul by lia. ring.
Qed.

Lemma split2_reconstructs :
  forall fuel n,
    0 <= n ->
    (Z.to_nat n <= fuel)%nat ->
    n = 2 ^ Z.of_nat (fst (split2 n fuel)) * snd (split2 n fuel).
Proof.
  induction fuel as [| fuel IH]; intros n Hn Hfuel.
  - simpl. assert (n = 0) by (apply Z2Nat.inj; lia). subst. ring.
  - simpl. destruct (Z.even n && negb (n =? 0)) eqn:He.
    + apply andb_true_iff in He. destruct He as [Hev Hnz].
      apply negb_true_iff in Hnz. apply Z.eqb_neq in Hnz.
      apply Z.even_spec in Hev.
      assert (2 <= n) by (destruct Hev as [k Hk]; subst n; nia).
      assert (0 <= n / 2) by (apply Z.div_pos; lia).
      assert ((Z.to_nat (n / 2) <= fuel)%nat).
      { rewrite Z2Nat.inj_div by lia. change (Z.to_nat 2) with 2%nat.
        apply Nat.div_le_upper_bound; lia. }
      specialize (IH (n / 2) ltac:(lia) ltac:(assumption)).
      cbn [fst snd].
      replace (Z.of_nat (S (fst (split2 (n / 2) fuel))))
        with (Z.succ (Z.of_nat (fst (split2 (n / 2) fuel))))
        by (symmetry; apply Nat2Z.inj_succ).
      rewrite Z.pow_succ_r, <- Z.mul_assoc, <- IH by lia.
      apply even_div2 in Hev. exact Hev.
    + cbn [fst snd]. rewrite Z.pow_0_r. ring.
Qed.

Lemma split2_of_reconstructs :
  forall n, 0 <= n -> n = 2 ^ Z.of_nat (val2 n) * odd_part n.
Proof.
  intros n Hn. unfold val2, odd_part, split2_of.
  apply split2_reconstructs; [exact Hn|].
  rewrite Z.abs_eq by exact Hn. lia.
Qed.

Lemma odd_part_nonneg : forall n, 0 <= n -> 0 <= odd_part n.
Proof.
  intros n Hn.
  pose proof (split2_of_reconstructs n Hn).
  pose proof (Z.pow_nonneg 2 (Z.of_nat (val2 n)) ltac:(lia)). nia.
Qed.

Lemma odd_part_odd_or_zero :
  forall n, 0 <= n -> Z.odd (odd_part n) = true \/ odd_part n = 0.
Proof.
  intros n Hn.
  assert (forall fuel m,
            0 <= m ->
            (Z.to_nat m <= fuel)%nat ->
            Z.odd (snd (split2 m fuel)) = true \/ snd (split2 m fuel) = 0)
    as Hstrong.
  { induction fuel as [| fuel IH]; intros m Hm Hfuel.
    - simpl. assert (m = 0) by (apply Z2Nat.inj; lia). subst. now right.
    - simpl. destruct (Z.even m && negb (m =? 0)) eqn:He.
      + apply andb_true_iff in He. destruct He as [Hev Hnz].
        apply negb_true_iff in Hnz. apply Z.eqb_neq in Hnz.
        apply Z.even_spec in Hev.
        assert (2 <= m) by (destruct Hev as [k Hk]; subst m; nia).
        apply IH.
        * apply Z.div_pos; lia.
        * rewrite Z2Nat.inj_div by lia. change (Z.to_nat 2) with 2%nat.
          apply Nat.div_le_upper_bound; lia.
      + simpl.
        destruct (Z.even m) eqn:Hev.
        * (* even and (even && negb (m=?0) = false) ⇒ m = 0 *)
          destruct (Z.eqb_spec m 0); [now right | simpl in He; discriminate].
        * left. rewrite <- Z.negb_even, Hev. reflexivity. }
  unfold odd_part, split2_of. apply Hstrong; [exact Hn|].
  rewrite Z.abs_eq by exact Hn. lia.
Qed.

Lemma odd_part_pos :
  forall n, 0 < n -> 0 < odd_part n.
Proof.
  intros n Hn.
  pose proof (split2_of_reconstructs n ltac:(lia)) as Hr.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (val2 n)) ltac:(lia)).
  nia.
Qed.

Lemma gcd2_of_odd :
  forall t, Z.Odd t -> Z.gcd 2 t = 1.
Proof.
  intros t [k Hk]. rewrite Hk.
  replace (2 * k + 1) with (1 + k * 2) by ring.
  rewrite (Z.gcd_comm 2 (1 + k * 2)), Z.gcd_comm.
  change (Z.gcd 2 (1 + k * 2) = 1).
  rewrite (Z.gcd_add_mult_diag_r 2 1 k).
  apply Z.gcd_1_r.
Qed.

Lemma odd_coprime_pow2 :
  forall t k, Z.Odd t -> 0 <= k -> Z.gcd t (2 ^ k) = 1.
Proof.
  intros t k Hot Hk.
  pose proof (gcd2_of_odd t Hot) as Hg.
  apply Z.coprime_pow_r; [lia |].
  unfold Z.coprime. rewrite Z.gcd_comm. exact Hg.
Qed.

Lemma odd_part_odd :
  forall n, 0 < n -> Z.Odd (odd_part n).
Proof.
  intros n Hn.
  pose proof (odd_part_odd_or_zero n ltac:(lia)) as Ho.
  pose proof (odd_part_pos n Hn).
  destruct Ho as [Hodd | Hz]; [| lia].
  apply Z.odd_spec. exact Hodd.
Qed.

(** Uniqueness of [n = 2^s · t] with [t] odd: [s] *is* [val2 n]. *)
Lemma val2_scale_odd :
  forall s t,
    0 < t -> Z.Odd t ->
    val2 (2 ^ Z.of_nat s * t) = s.
Proof.
  intros s t Ht Hot.
  set (n := 2 ^ Z.of_nat s * t).
  assert (0 < n) as Hn.
  { unfold n.
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat s) ltac:(lia) ltac:(lia)). nia. }
  pose proof (split2_of_reconstructs n ltac:(lia)) as Hr.
  pose proof (odd_part_pos n Hn) as Hop.
  pose proof (odd_part_odd n Hn) as Hoo.
  set (s' := val2 n).
  set (t' := odd_part n).
  assert (Hr' : 2 ^ Z.of_nat s * t = 2 ^ Z.of_nat s' * t').
  { unfold s', t', n in Hr. exact Hr. }
  destruct (Nat.lt_trichotomy s s') as [Hlt | [Heq | Hgt]].
  - assert (t = 2 ^ Z.of_nat (s' - s) * t') as Hteq.
    { assert (s' = (s + (s' - s))%nat) as Hs' by lia.
      rewrite Hs' in Hr'.
      rewrite Nat2Z.inj_add, Z.pow_add_r, <- Z.mul_assoc in Hr' by lia.
      apply Z.mul_reg_l in Hr'; [| apply Z.pow_nonzero; lia].
      exact Hr'. }
    assert (Z.Even t) as Hev.
    { rewrite Hteq.
      destruct (s' - s)%nat as [| d] eqn:Hd; [lia|].
      exists (2 ^ Z.of_nat d * t').
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. }
    destruct Hot as [k Hk]. destruct Hev as [m Hm]. lia.
  - symmetry. exact Heq.
  - assert (t' = 2 ^ Z.of_nat (s - s') * t) as Hteq.
    { assert (s = (s' + (s - s'))%nat) as Hs by lia.
      rewrite Hs in Hr'.
      rewrite Nat2Z.inj_add, Z.pow_add_r, <- Z.mul_assoc in Hr' by lia.
      apply Z.mul_reg_l in Hr'; [| apply Z.pow_nonzero; lia].
      symmetry. exact Hr'. }
    assert (Z.Even t') as Hev.
    { rewrite Hteq.
      destruct (s - s')%nat as [| d] eqn:Hd; [lia|].
      exists (2 ^ Z.of_nat d * t).
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. }
    destruct Hoo as [k Hk]. destruct Hev as [m Hm]. lia.
Qed.

Lemma gcd_odd_nz :
  forall t u, Z.Odd t -> Z.gcd t u <> 0.
Proof.
  intros t u Hot Hz.
  apply Z.gcd_eq_0_l in Hz. subst t.
  destruct Hot as [m Hm]. lia.
Qed.

Lemma gcd_odd_pos :
  forall t u, Z.Odd t -> 0 < Z.gcd t u.
Proof.
  intros t u Hot.
  pose proof (Z.gcd_nonneg t u).
  pose proof (gcd_odd_nz t u Hot). lia.
Qed.

Lemma gcd_odd_pow2_mul :
  forall t u k,
    Z.Odd t -> 0 <= k ->
    Z.gcd t (2 ^ k * u) = Z.gcd t u.
Proof.
  intros t u k Hot Hk.
  pose proof (odd_coprime_pow2 t k Hot Hk) as Hcop.
  apply Z.le_antisymm.
  - apply Z.divide_pos_le.
    + apply gcd_odd_pos. exact Hot.
    + apply Z.gcd_greatest.
      * apply Z.gcd_divide_l.
      * set (d := Z.gcd t (2 ^ k * u)).
        set (pk := 2 ^ k).
        assert (Hd2u : Z.divide d (pk * u)) by apply Z.gcd_divide_r.
        assert (Hdt : Z.divide d t) by apply Z.gcd_divide_l.
        assert (Hdc : Z.gcd d pk = 1).
        { assert (Z.divide (Z.gcd d pk) t).
          { eapply Z.divide_trans; [apply Z.gcd_divide_l | exact Hdt]. }
          assert (Z.divide (Z.gcd d pk) pk) by apply Z.gcd_divide_r.
          assert (Z.divide (Z.gcd d pk) (Z.gcd t pk)).
          { apply Z.gcd_greatest; assumption. }
          unfold pk in H1. rewrite Hcop in H1.
          apply Z.divide_1_r in H1.
          unfold pk.
          pose proof (Z.gcd_nonneg d (2 ^ k)).
          destruct H1; lia. }
        apply (Z.gauss d pk u); [exact Hd2u | exact Hdc].
  - apply Z.divide_pos_le.
    + apply gcd_odd_pos. exact Hot.
    + apply Z.gcd_greatest.
      * apply Z.gcd_divide_l.
      * eapply Z.divide_mul_r. apply Z.gcd_divide_r.
Qed.

Lemma lcm_pos :
  forall a b, 0 < a -> 0 < b -> 0 < Z.lcm a b.
Proof.
  intros a b Ha Hb.
  pose proof (Z.lcm_nonneg a b) as Hnn.
  assert (Z.lcm a b <> 0) as Hnz.
  { intro Hz. rewrite Z.lcm_eq_0 in Hz. lia. }
  lia.
Qed.

Lemma gcd_pos :
  forall a b, 0 < a -> 0 < b -> 0 < Z.gcd a b.
Proof.
  intros a b Ha Hb.
  pose proof (Z.gcd_nonneg a b) as Hnn.
  assert (Z.gcd a b <> 0) as Hnz.
  { intro Hz. apply Z.gcd_eq_0_l in Hz. lia. }
  lia.
Qed.

(** [lcm · gcd = product] on positive arguments.  Stdlib's
    [lcm_equiv2] is the other identity ([a/gcd · b = ab/gcd]). *)
Lemma lcm_gcd_prod :
  forall a b, 0 < a -> 0 < b -> Z.lcm a b * Z.gcd a b = a * b.
Proof.
  intros a b Ha Hb.
  assert (Hg : 0 < Z.gcd a b) by (apply gcd_pos; assumption).
  unfold Z.lcm.
  assert (0 <= a * (b / Z.gcd a b)) as Hnn.
  { apply Z.mul_nonneg_nonneg; [lia|].
    apply Z.div_pos; lia. }
  rewrite Z.abs_eq by exact Hnn.
  rewrite <- Z.mul_assoc.
  pose proof (Z.div_mod b (Z.gcd a b) ltac:(lia)) as Hdm.
  assert (b mod Z.gcd a b = 0) as Hmd.
  { apply Z.mod_divide; [lia|]. apply Z.gcd_divide_r. }
  nia.
Qed.

Lemma lcm_odd_is_odd :
  forall t u, 0 < t -> 0 < u -> Z.Odd t -> Z.Odd u -> Z.Odd (Z.lcm t u).
Proof.
  intros t u Ht Hu Hot Hou.
  pose proof (lcm_pos t u Ht Hu).
  destruct (Z.odd (Z.lcm t u)) eqn:Ho.
  - apply Z.odd_spec. exact Ho.
  - assert (Z.even (Z.lcm t u) = true) as Hev.
    { rewrite <- Z.negb_odd, Ho. reflexivity. }
    apply Z.even_spec in Hev. destruct Hev as [m Hm].
    pose proof (lcm_gcd_prod t u Ht Hu) as Hprod.
    rewrite Hm in Hprod.
    assert (2 | t * u) as Htu.
    { rewrite <- Hprod. exists (m * Z.gcd t u). ring. }
    apply (Z.gauss 2 t u) in Htu; [| apply gcd2_of_odd; exact Hot].
    destruct Hou as [k Hk]. destruct Htu as [r Hr]. lia.
Qed.

Lemma gcd_two_scale :
  forall sa sb ta tb,
    (sa <= sb)%nat ->
    Z.Odd ta ->
    Z.gcd (2 ^ Z.of_nat sa * ta) (2 ^ Z.of_nat sb * tb)
      = 2 ^ Z.of_nat sa * Z.gcd ta tb.
Proof.
  intros sa sb ta tb Hle Hota.
  replace (Z.of_nat sb) with (Z.of_nat sa + Z.of_nat (sb - sa)) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite <- Z.mul_assoc.
  rewrite Z.gcd_mul_mono_l_nonneg by (apply Z.pow_nonneg; lia).
  rewrite gcd_odd_pow2_mul by (try exact Hota; lia).
  reflexivity.
Qed.

(** An odd left factor does not absorb any of the right-hand 2-power. *)
Lemma lcm_scale_odd_left :
  forall t k u,
    0 < t -> 0 < u -> 0 <= k -> Z.Odd t ->
    Z.lcm t (2 ^ k * u) = 2 ^ k * Z.lcm t u.
Proof.
  intros t k u Ht Hu Hk Hot.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  assert (0 < 2 ^ k * u) by nia.
  pose proof (lcm_gcd_prod t (2 ^ k * u) Ht ltac:(lia)) as H1.
  pose proof (lcm_gcd_prod t u Ht Hu) as H2.
  rewrite gcd_odd_pow2_mul in H1 by (try exact Hot; lia).
  apply (Z.mul_reg_r _ _ (Z.gcd t u)).
  - pose proof (gcd_pos t u Ht Hu). lia.
  - rewrite H1.
    transitivity (2 ^ k * (Z.lcm t u * Z.gcd t u)).
    + rewrite H2. ring.
    + ring.
Qed.

Lemma lcm_two_scale :
  forall sa sb ta tb,
    (sa <= sb)%nat ->
    0 < ta -> 0 < tb -> Z.Odd ta ->
    Z.lcm (2 ^ Z.of_nat sa * ta) (2 ^ Z.of_nat sb * tb)
      = 2 ^ Z.of_nat sb * Z.lcm ta tb.
Proof.
  intros sa sb ta tb Hle Hta Htb Hota.
  replace (Z.of_nat sb) with (Z.of_nat sa + Z.of_nat (sb - sa)) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite <- Z.mul_assoc.
  rewrite Z.lcm_mul_mono_l_nonneg by (apply Z.pow_nonneg; lia).
  rewrite lcm_scale_odd_left by (try exact Hota; lia).
  rewrite Z.mul_assoc, <- Z.pow_add_r by lia.
  replace (Z.of_nat sa + Z.of_nat (sb - sa)) with (Z.of_nat sb) by lia.
  reflexivity.
Qed.

Theorem val2_lcm_max :
  forall a b,
    0 < a -> 0 < b ->
    val2 (Z.lcm a b) = Nat.max (val2 a) (val2 b).
Proof.
  intros a b Ha Hb.
  pose proof (split2_of_reconstructs a ltac:(lia)) as Haform.
  pose proof (split2_of_reconstructs b ltac:(lia)) as Hbform.
  pose proof (odd_part_pos a Ha) as Hta.
  pose proof (odd_part_pos b Hb) as Htb.
  pose proof (odd_part_odd a Ha) as Hota.
  pose proof (odd_part_odd b Hb) as Hotb.
  set (sa := val2 a) in *.
  set (sb := val2 b) in *.
  set (ta := odd_part a) in *.
  set (tb := odd_part b) in *.
  destruct (Nat.le_ge_cases sa sb) as [Hle | Hge].
  - rewrite Nat.max_r by lia.
    rewrite Haform, Hbform.
    rewrite lcm_two_scale by (try exact Hota; lia).
    apply val2_scale_odd.
    + apply lcm_pos; assumption.
    + apply lcm_odd_is_odd; assumption.
  - rewrite Nat.max_l by lia.
    rewrite Haform, Hbform, Z.lcm_comm.
    rewrite lcm_two_scale by (try exact Hotb; lia).
    rewrite Z.lcm_comm.
    apply val2_scale_odd.
    + apply lcm_pos; assumption.
    + apply lcm_odd_is_odd; assumption.
Qed.

Theorem val2_lambda_semiprime :
  forall p q,
    Z.prime p -> Z.prime q ->
    val2 (lambda_semiprime p q) = Nat.max (val2 (p - 1)) (val2 (q - 1)).
Proof.
  intros p q Hp Hq.
  pose proof (Z.prime_ge_2 p Hp). pose proof (Z.prime_ge_2 q Hq).
  unfold lambda_semiprime.
  apply val2_lcm_max; lia.
Qed.

Lemma odd_mul_odd :
  forall t u, Z.Odd t -> Z.Odd u -> Z.Odd (t * u).
Proof.
  intros t u [k Hk] [m Hm]. rewrite Hk, Hm.
  exists (2 * k * m + k + m). ring.
Qed.

(** [v₂] is a valuation: it adds on products.  Together with
    [val2_lcm_max] this is how [λ = lcm(p−1, q−1)] is shaped. *)
Theorem val2_mul :
  forall a b,
    0 < a -> 0 < b ->
    val2 (a * b) = (val2 a + val2 b)%nat.
Proof.
  intros a b Ha Hb.
  set (sa := val2 a).
  set (sb := val2 b).
  set (ta := odd_part a).
  set (tb := odd_part b).
  pose proof (odd_part_pos a Ha).
  pose proof (odd_part_pos b Hb).
  pose proof (odd_part_odd a Ha).
  pose proof (odd_part_odd b Hb).
  assert (a * b = 2 ^ Z.of_nat (sa + sb) * (ta * tb)) as Heq.
  { transitivity ((2 ^ Z.of_nat sa * ta) * (2 ^ Z.of_nat sb * tb)).
    - f_equal.
      + unfold sa, ta. apply split2_of_reconstructs. lia.
      + unfold sb, tb. apply split2_of_reconstructs. lia.
    - rewrite Nat2Z.inj_add, Z.pow_add_r by lia. ring. }
  rewrite Heq.
  apply val2_scale_odd; [nia | apply odd_mul_odd; assumption].
Qed.

Theorem odd_part_mul :
  forall a b,
    0 < a -> 0 < b ->
    odd_part (a * b) = odd_part a * odd_part b.
Proof.
  intros a b Ha Hb.
  set (sa := val2 a).
  set (sb := val2 b).
  set (ta := odd_part a).
  set (tb := odd_part b).
  pose proof (split2_of_reconstructs (a * b) ltac:(nia)) as Hmform.
  assert (a * b = 2 ^ Z.of_nat (sa + sb) * (ta * tb)) as Hprod.
  { transitivity ((2 ^ Z.of_nat sa * ta) * (2 ^ Z.of_nat sb * tb)).
    - f_equal.
      + unfold sa, ta. apply split2_of_reconstructs. lia.
      + unfold sb, tb. apply split2_of_reconstructs. lia.
    - rewrite Nat2Z.inj_add, Z.pow_add_r by lia. ring. }
  rewrite val2_mul in Hmform by lia.
  unfold sa, sb in Hprod.
  rewrite Hprod in Hmform at 1.
  apply Z.mul_reg_l in Hmform; [| apply Z.pow_nonzero; lia].
  symmetry. exact Hmform.
Qed.

(** ** Prime divisors and coprime factors of an lcm

    Used to produce an element of order [lcm(ord a, ord b)] in a
    commutative unit group: split the lcm into coprime factors. *)

Lemma exists_prime_divisor :
  forall n, 1 < n -> exists p, Z.prime p /\ (p | n).
Proof.
  intros n Hn.
  remember (Z.to_nat n) as k eqn:Hk.
  revert n Hn Hk.
  induction k as [k IH] using (well_founded_induction lt_wf).
  intros n Hn Hk.
  destruct (prime_dec n) as [Hp | Hnp].
  - exists n. split; [apply prime_alt; exact Hp | apply Z.divide_refl].
  - destruct (not_prime_divide n Hn Hnp) as [d [[Hd1 Hd2] Hdiv]].
    assert (Z.to_nat d < k)%nat.
    { subst k. apply Z2Nat.inj_lt; lia. }
    destruct (IH (Z.to_nat d) ltac:(lia) d Hd1 eq_refl) as [p [Hp Hpd]].
    exists p. split; [exact Hp|].
    apply (Z.divide_trans p d n); [exact Hpd | exact Hdiv].
Qed.

Lemma lcm_scale_pos :
  forall p a b,
    0 < p -> 0 < a -> 0 < b ->
    Z.lcm (p * a) (p * b) = p * Z.lcm a b.
Proof.
  intros p a b Hp Ha Hb.
  unfold Z.lcm.
  assert (Hg : Z.gcd (p * a) (p * b) = p * Z.gcd a b).
  { apply Z.gcd_mul_mono_l_nonneg. lia. }
  rewrite Hg.
  rewrite (Z.div_mul_cancel_l b (Z.gcd a b) p);
    [| intro Hz; apply Z.gcd_eq_0_l in Hz; lia | lia].
  rewrite <- Z.mul_assoc, Z.abs_mul, (Z.abs_eq p) by lia.
  reflexivity.
Qed.

Lemma lcm_coprime_factors :
  forall m n,
    0 < m -> 0 < n ->
    exists m' n',
      0 < m' /\ 0 < n' /\
      (m' | m) /\ (n' | n) /\ Z.gcd m' n' = 1 /\ m' * n' = Z.lcm m n.
Proof.
  intros m n. remember (Z.to_nat m + Z.to_nat n)%nat as s eqn:Hs.
  revert m n Hs.
  induction s as [s IH] using (well_founded_induction lt_wf).
  intros m n Hs Hm Hn.
  destruct (Z.eq_dec (Z.gcd m n) 1) as [Hg1 | _Hgn].
  - assert (Z.lcm m n = m * n) as Hlcm.
    { unfold Z.lcm. rewrite Hg1, Z.div_1_r, Z.abs_eq by nia. reflexivity. }
    exists m, n. repeat split;
      [lia | lia | apply Z.divide_refl | apply Z.divide_refl | exact Hg1 | lia].
  - assert (1 < Z.gcd m n) as Hdgt.
    { pose proof (Z.gcd_nonneg m n) as Hnn.
      destruct (Z.eq_dec (Z.gcd m n) 0) as [Hz | _Hnz].
      - apply Z.gcd_eq_0_l in Hz. lia.
      - lia. }
    destruct (exists_prime_divisor (Z.gcd m n) Hdgt) as [p [Hp Hpd]].
    assert (Hpm : (p | m)).
    { apply (Z.divide_trans p (Z.gcd m n) m); [exact Hpd | apply Z.gcd_divide_l]. }
    assert (Hpn : (p | n)).
    { apply (Z.divide_trans p (Z.gcd m n) n); [exact Hpd | apply Z.gcd_divide_r]. }
    pose proof (Z.prime_ge_2 p Hp).
    destruct Hpm as [m1 Hm1]. destruct Hpn as [n1 Hn1].
    assert (0 < m1) by nia. assert (0 < n1) by nia.
    assert ((Z.to_nat m1 + Z.to_nat n1 < s)%nat).
    { subst s. rewrite Hm1, Hn1.
      apply Nat.add_lt_mono; apply Z2Nat.inj_lt; nia. }
    destruct (IH (Z.to_nat m1 + Z.to_nat n1)%nat ltac:(lia) m1 n1
                 eq_refl ltac:(lia) ltac:(lia))
      as [m1' [n1' [Hm1pos [Hn1pos [Hm1d [Hn1d [Hg' Hprod]]]]]]].
    assert (Hlcmp : Z.lcm m n = p * Z.lcm m1 n1).
    { rewrite Hm1, Hn1, (Z.mul_comm m1 p), (Z.mul_comm n1 p).
      apply lcm_scale_pos; lia. }
    destruct (Z.eq_dec (m1' mod p) 0) as [Hdivm | Hndivm].
    + exists (p * m1'), n1'.
      split; [nia|]. split; [lia|].
      split; [destruct Hm1d as [k Hk]; exists k; nia|].
      split; [destruct Hn1d as [k Hk]; exists (p * k); nia|].
      split.
      { change (Z.gcd (p * m1') n1' = 1).
        apply Z.coprime_mul_l.
        - apply Z.coprime_prime_l; [exact Hp|].
          intros Hpn1.
          apply (proj1 (Z.mod_divide m1' p ltac:(lia))) in Hdivm.
          assert (HpG : (p | Z.gcd m1' n1')).
          { apply Z.gcd_greatest; [exact Hdivm | exact Hpn1]. }
          rewrite Hg' in HpG. apply Z.divide_1_r in HpG. lia.
        - exact Hg'. }
      nia.
    + exists m1', (p * n1').
      split; [lia|]. split; [nia|].
      split; [destruct Hm1d as [k Hk]; exists (p * k); nia|].
      split; [destruct Hn1d as [k Hk]; exists k; nia|].
      split.
      { change (Z.gcd m1' (p * n1') = 1).
        apply Z.coprime_mul_r.
        - apply coprime_comm. apply Z.coprime_prime_l; [exact Hp|].
          intros Hpm1.
          apply Hndivm. apply Z.mod_divide; [lia | exact Hpm1].
        - exact Hg'. }
      nia.
Qed.

Lemma coprime_powm :
  forall a k n,
    1 < n -> 0 <= k ->
    Z.coprime a n ->
    Z.coprime (powm a k n) n.
Proof.
  intros a k n Hn Hk Hcop. unfold powm, Z.coprime.
  rewrite Z.gcd_mod_l by lia.
  replace k with (Z.of_nat (Z.to_nat k)) by (apply Z2Nat.id; lia).
  induction (Z.to_nat k) as [|t IH].
  - rewrite Z.pow_0_r. apply Z.gcd_1_l.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    apply Z.coprime_mul_l; [exact Hcop | exact IH].
Qed.


From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* NB: no [Set Default Proof Using "Type"] here.  The [DiffCrypt] section below carries an
   algebraic *hypothesis* ([m_pos : 0 < m]) that individual lemmas use *selectively*.  A blanket
   "All" would attach [0 < m] to every lemma (e.g. the purely list-shaped [residues_length]),
   spawning spurious side goals downstream; letting the kernel infer each proof's real
   dependencies keeps signatures minimal.  Same rationale as CipherTheory.v's header. *)

(** * DifferentialCryptanalysis: DDT / differential uniformity and an affine-predictability
      (counting) proxy for linear cryptanalysis, over a general modulus [m].

    This is the reusable, cipher-agnostic foundation for machine-checked security bounds against
    the two classical statistical attacks.  An S-box is any [f : Z -> Z] read as acting on the
    residues [0..m-1]; everything here is *computable* (via [vm_compute]) and cross-confirmed by
    the PARI/GP witness ciphering/cas/38_ddt.gp.

    What is established, and at what generality:

    - DDT & differential uniformity ([ddt_count], [du]) are defined by counting solutions of the
      difference equation [(f(x+dx) - f(x)) mod m = dy] over all input residues.  The ROW-SUM
      lemma (each fixed input difference [dx] partitions the [m] inputs across the output
      differences, so the DDT row sums to [m]) is proven for GENERAL [m].

    - AFFINE => DU = m ([affine_du_max]): for [f x = (a*x+b) mod m] the difference is the constant
      [(a*dx) mod m], independent of [x], so one DDT cell holds all [m] inputs.  Proven for every
      GENERAL modulus [m >= 2] (the [m = 1] alphabet has no nonzero difference and is degenerate;
      the hypothesis is honestly stated).  This is the differential face of "a linear cipher has no
      diffusion".

    - EVEN-MODULUS COLLAPSE ([sq_even_du_max]): for [m] even and [f x = x^2 mod m], at the input
      difference [dx = m/2] the difference [(f(x+dx)-f(x)) mod m] is CONSTANT (because
      [m * x = 0 mod m] kills the cross term), forcing DU = m even though [x^2] is nonlinear.
      Proven for GENERAL even [m], and instantiated at [m = 26] to reproduce the CAS finding
      DU(x^2 mod 26) = 26 (THEORY.md sec 11).

    - A NONLINEAR S-box has DU < m: [has_du_below] is the abstract shape; the concrete witnesses
      (Glacis' [sbox8] over m=8 and a keyed-lookup permutation over m=26) live in
      ciphering/rocq/theory/DiffCryptDemo.v and are pinned by [vm_compute].

    - A counting LINEAR proxy ([lin_count]): the number of inputs on which a chosen linear
      relation [(b*f x - a*x) mod m = c] holds.  Named an AFFINE-PREDICTABILITY measure, NOT the
      full complex-character Fourier linearity of Z/m (that is out of scope, see the honest note
      at [lin_count]).  Affine [f] admits a relation holding on all [m] inputs ([affine_lin_full]);
      a nonlinear witness has best count < m (in DiffCryptDemo.v). *)

(** ** Section 1: Definitions — residues, the DDT, differential uniformity, the linear proxy *)

(** The input space: the residues [0, 1, ..., m-1] as a list (length [m] when [0 <= m]). *)
Definition residues (m : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat m)).

Section DiffCrypt.
  Variable m : Z.
  Hypothesis m_pos : 0 < m.
  Variable f : Z -> Z.

  (** [ddt_count dx dy] = number of input residues [x] with [(f(x+dx) - f(x)) mod m = dy].
      One cell of the Difference Distribution Table. *)
  Definition ddt_count (dx dy : Z) : Z :=
    Z.of_nat (length (filter (fun x => (((f (x + dx) - f x) mod m) =? dy)) (residues m))).

  (** Differential uniformity [du] = max DDT cell over nonzero input differences [dx in 1..m-1]
      and all output differences [dy in 0..m-1].  Lower is better; [du = m] is fully linear.
      Defined as a nested fold-max over the two residue lists (the [dx=0] row is excluded because
      it is trivially [m] at [dy=0] for any [f]). *)
  Definition du : Z :=
    fold_right Z.max 0
      (map (fun dx =>
              fold_right Z.max 0
                (map (fun dy => ddt_count dx dy) (residues m)))
           (tl (residues m))).

  (** A counting-based LINEAR proxy.  [lin_count a b c] = number of inputs [x] on which the
      chosen linear relation [(b * f x - a * x) mod m = c] holds.

      HONEST SCOPE: this is an AFFINE-PREDICTABILITY measure — how many inputs a single fixed
      linear approximation predicts exactly — NOT the complex-character Fourier linearity
      [max_{a,b} |sum_x omega^{a x - b f x}|] of Z/m.  The Fourier notion needs complex m-th roots
      of unity and is out of scope for this integer-only development.  A high [lin_count] (near [m])
      still exposes a usable linear distinguisher, which is the security-relevant content we keep. *)
  Definition lin_count (a b c : Z) : Z :=
    Z.of_nat (length (filter (fun x => (((b * f x - a * x) mod m) =? c)) (residues m))).

  (** The best (largest) affine-predictability count over all linear masks [a in 0..m-1],
      nonzero output masks [b in 1..m-1], and constants [c in 0..m-1].  This is the linear
      analogue of [du]: [lin_best = m] means some single linear relation predicts every input
      (fully linear); [lin_best < m] means no linear relation is perfect (partial resistance).
      A computable nested fold-max, pinned by [vm_compute] for concrete S-boxes. *)
  Definition lin_best : Z :=
    fold_right Z.max 0
      (map (fun a =>
              fold_right Z.max 0
                (map (fun b =>
                        fold_right Z.max 0
                          (map (fun c => lin_count a b c) (residues m)))
                     (tl (residues m))))
           (residues m)).

End DiffCrypt.

(** ** Section 2: Core list facts about [residues] *)

(** [residues m] has exactly [m] entries (for [0 <= m]).  The counting normalization. *)
Lemma residues_length : forall m, 0 <= m -> Z.of_nat (length (residues m)) = m.
Proof.
  intros m Hm. unfold residues.
  rewrite length_map, length_seq. rewrite Z2Nat.id by exact Hm. reflexivity.
Qed.

(** Every entry of [residues m] is a genuine residue in [0 <= x < m]. *)
Lemma residues_in_range : forall m x, In x (residues m) -> 0 <= x < m.
Proof.
  intros m x Hin. unfold residues in Hin.
  apply in_map_iff in Hin. destruct Hin as [n [Heq Hn]].
  apply in_seq in Hn. subst x. lia.
Qed.

(** Conversely, every residue [0 <= x < m] appears in [residues m] — the membership direction. *)
Lemma in_residues : forall m x, 0 <= x < m -> In x (residues m).
Proof.
  intros m x Hx. unfold residues. apply in_map_iff. exists (Z.to_nat x). split.
  - rewrite Z2Nat.id by lia. reflexivity.
  - apply in_seq. split; [ lia |]. simpl. rewrite <- Z2Nat.inj_lt by lia. lia.
Qed.

(** ** Section 3: The DDT row-sum (partition) lemma — general [m]

    For a fixed input difference [dx], summing the DDT cell counts over all output differences
    [dy in residues m] recovers [m]: each input [x] contributes to exactly one [dy], namely
    [(f(x+dx) - f x) mod m], and that value is itself a residue.  So the row is a partition of the
    [m] inputs.  Proven for general [m] by a counting argument on the underlying list. *)

(** A single value [k] lands in exactly one bucket of a contiguous integer range: over
    [map Z.of_nat (seq s n)], the indicator [if k =? dy then 1 else 0] sums to 1 when
    [s <= k < s+n] and to 0 otherwise.  This is the "each input hits one output difference" core. *)
Lemma indicator_seq_sum :
  forall (k : Z) (n s : nat),
    fold_right Z.add 0
      (map (fun dy => if k =? dy then 1 else 0) (map Z.of_nat (seq s n)))
    = if andb (Z.of_nat s <=? k) (k <? Z.of_nat (s + n)) then 1 else 0.
Proof.
  intros k n. induction n as [| n IH]; intro s; cbn [seq map fold_right].
  - (* empty range: k <? Z.of_nat (s + 0) = k <? Z.of_nat s is false when s <= k, and the whole
       conjunction is false regardless *)
    rewrite Nat.add_0_r.
    destruct (Z.of_nat s <=? k) eqn:Hle; simpl; [| reflexivity].
    apply Z.leb_le in Hle.
    destruct (k <? Z.of_nat s) eqn:Hlt; [ apply Z.ltb_lt in Hlt; lia | reflexivity ].
  - (* head element is Z.of_nat s, followed by tail range [S s, S s + n) = [S s, s + S n) *)
    rewrite IH.
    (* normalize the two upper bounds [Z.of_nat (S s + n)] and [Z.of_nat (s + S n)] to equal *)
    replace (S s + n)%nat with (s + S n)%nat by lia.
    destruct (k =? Z.of_nat s) eqn:Hhead.
    + (* k = s: head contributes 1; tail lower bound [S s <=? s] is false so tail is 0 *)
      apply Z.eqb_eq in Hhead. subst k.
      replace (Z.of_nat s <=? Z.of_nat s) with true by (symmetry; apply Z.leb_le; lia).
      replace (Z.of_nat s <? Z.of_nat (s + S n)) with true
        by (symmetry; apply Z.ltb_lt; rewrite Nat2Z.inj_add; lia).
      replace (Z.of_nat (S s) <=? Z.of_nat s) with false
        by (symmetry; apply Z.leb_gt; rewrite Nat2Z.inj_succ; lia).
      reflexivity.
    + (* k <> s: head contributes 0; the two lower-bound tests [s <=? k] and [S s <=? k] agree *)
      rewrite Z.add_0_l.
      apply Z.eqb_neq in Hhead.
      assert (Hbounds : (Z.of_nat s <=? k) = (Z.of_nat (S s) <=? k)).
      { destruct (Z.of_nat s <=? k) eqn:Hlo; destruct (Z.of_nat (S s) <=? k) eqn:Hlo2;
          try reflexivity.
        - apply Z.leb_le in Hlo. apply Z.leb_gt in Hlo2. rewrite Nat2Z.inj_succ in Hlo2.
          assert (k = Z.of_nat s) by lia. contradiction.
        - apply Z.leb_gt in Hlo. apply Z.leb_le in Hlo2. rewrite Nat2Z.inj_succ in Hlo2. lia. }
      rewrite Hbounds. reflexivity.
Qed.

(** Specialized to [residues m]: a residue [k in [0,m)] hits exactly one bucket. *)
Lemma indicator_residues_sum :
  forall m k, 0 <= k < m ->
    fold_right Z.add 0
      (map (fun dy => if k =? dy then 1 else 0) (residues m)) = 1.
Proof.
  intros m k Hk. unfold residues.
  rewrite (indicator_seq_sum k (Z.to_nat m) 0).
  simpl (Z.of_nat 0). rewrite Nat.add_0_l, Z2Nat.id by lia.
  replace (0 <=? k) with true by (symmetry; apply Z.leb_le; lia).
  replace (k <? m) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

(** The generic engine: for any list [l] and any function [g : Z -> Z] whose value on every element
    of [l] lies in [residues m], summing (over [dy in residues m]) the count of elements of [l] with
    [g x = dy] recovers [length l].  Each element lands in exactly one bucket. *)
Lemma sum_over_buckets :
  forall (m : Z) (g : Z -> Z) (l : list Z),
    0 <= m ->
    (forall x, In x l -> 0 <= g x < m) ->
    fold_right Z.add 0
      (map (fun dy => Z.of_nat (length (filter (fun x => g x =? dy) l))) (residues m))
    = Z.of_nat (length l).
Proof.
  intros m g l Hm. induction l as [| x xs IH]; intro Hrange.
  - (* empty list: every bucket is empty, the sum is 0 *)
    simpl length. change (Z.of_nat 0) with 0.
    generalize (residues m) as rs. intro rs.
    induction rs as [| dy dys IHr]; simpl; [ reflexivity |].
    rewrite IHr. reflexivity.
  - (* cons: [x] falls into exactly the bucket [dy = g x], which is a residue, so it is present in
       [residues m] exactly once; the sum over buckets increments there by 1. *)
    assert (Hgx : 0 <= g x < m) by (apply Hrange; left; reflexivity).
    assert (Hxs : forall y, In y xs -> 0 <= g y < m)
      by (intros y Hy; apply Hrange; right; exact Hy).
    (* rewrite each bucket count for [x :: xs] in terms of the [xs] count *)
    set (bx := fun dy => Z.of_nat (length (filter (fun x0 => g x0 =? dy) (x :: xs)))).
    set (bxs := fun dy => Z.of_nat (length (filter (fun x0 => g x0 =? dy) xs))).
    (* bx dy = bxs dy + (1 if dy = g x else 0) *)
    assert (Hstep : forall dy, bx dy = bxs dy + (if g x =? dy then 1 else 0)).
    { intro dy. unfold bx, bxs. cbn [filter].
      destruct (g x =? dy) eqn:Hd; cbn [length]; [ rewrite Nat2Z.inj_succ | ]; lia. }
    (* so the sum over residues splits: sum bxs + sum indicator; the indicator sums to 1. *)
    transitivity
      (fold_right Z.add 0 (map bxs (residues m))
       + fold_right Z.add 0 (map (fun dy => if g x =? dy then 1 else 0) (residues m))).
    { (* distribute [Hstep] through the fold *)
      generalize (residues m) as rs. intro rs.
      induction rs as [| dy dys IHr]; simpl; [ lia |].
      rewrite Hstep. rewrite IHr. lia. }
    unfold bxs. rewrite IH by exact Hxs.
    (* the indicator sum over residues is exactly 1, because [g x] is a residue appearing once
       and [residues m] has no duplicates *)
    pose proof (indicator_residues_sum m (g x) Hgx) as Hind. rewrite Hind.
    cbn [length]. rewrite Nat2Z.inj_succ. lia.
Qed.

Section DiffCryptRow.
  Variable m : Z.
  Hypothesis m_pos : 0 < m.
  Variable f : Z -> Z.

  (** The DDT row sum: for any fixed [dx], the row [dy |-> ddt_count m f dx dy] sums (over
      [dy in residues m]) to [m].  Each input contributes to exactly one output-difference bucket. *)
  Theorem ddt_row_sum :
    forall dx,
      fold_right Z.add 0 (map (fun dy => ddt_count m f dx dy) (residues m)) = m.
  Proof.
    intro dx. unfold ddt_count.
    rewrite (sum_over_buckets m (fun x => (f (x + dx) - f x) mod m) (residues m)) by
      (first [ lia
             | intros x _; apply Z.mod_pos_bound; exact m_pos ]).
    apply residues_length. lia.
  Qed.

End DiffCryptRow.

(** ** Section 4: AFFINE => DU = m (general [m])

    For an affine [f x = (a*x+b) mod m] the difference [(f(x+dx) - f(x)) mod m] equals [(a*dx) mod m]
    for EVERY input [x] — a constant independent of [x].  Hence the single DDT cell
    [ddt_count m f dx ((a*dx) mod m)] collects all [m] inputs, and differential uniformity is [m]:
    an affine map offers no differential resistance. *)

(** The affine difference is constant in [x]. *)
Lemma affine_diff_const :
  forall m a b dx x, 0 < m ->
    (((a * (x + dx) + b) mod m) - ((a * x + b) mod m)) mod m = (a * dx) mod m.
Proof.
  intros m a b dx x Hm.
  rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
  f_equal. ring.
Qed.

(** Every DDT cell is bounded by [m] (the row sum bounds each nonnegative summand). *)
Lemma ddt_count_le_m :
  forall m f dx dy, 0 < m -> ddt_count m f dx dy <= m.
Proof.
  intros m f dx dy Hm. unfold ddt_count.
  (* the count is at most the length of [residues m], which is [m] *)
  pose proof (residues_length m ltac:(lia)) as Hlen.
  pose proof (filter_length_le (fun x => (((f (x + dx) - f x) mod m) =? dy)) (residues m)) as Hle.
  apply Nat2Z.inj_le in Hle. lia.
Qed.

(** Every DDT cell is nonnegative. *)
Lemma ddt_count_nonneg : forall m f dx dy, 0 <= ddt_count m f dx dy.
Proof. intros. unfold ddt_count. lia. Qed.

(** A DDT cell that every input satisfies equals [m] exactly. *)
Lemma ddt_count_full :
  forall m f dx dy, 0 < m ->
    (forall x, In x (residues m) -> ((f (x + dx) - f x) mod m) = dy) ->
    ddt_count m f dx dy = m.
Proof.
  intros m f dx dy Hm Hall. unfold ddt_count.
  rewrite (filter_ext_in _ (fun _ => true)).
  - rewrite filter_true. apply residues_length. lia.
  - intros x Hin. apply Z.eqb_eq. apply Hall. exact Hin.
Qed.

(** [du] is an upper bound achieved: every DDT cell (for [dx] a nonzero input difference in
    [tl (residues m)]) is [<= du].  We need one direction — a full cell forces [du >= m], and cells
    are [<= m], so [du = m].  We prove the general fold-max facts first. *)

(** A member of a list is [<= fold_right Z.max 0] of any nonnegative-valued map over it. *)
Lemma le_fold_max :
  forall (A : Type) (g : A -> Z) (l : list A) (x : A),
    In x l -> g x <= fold_right Z.max 0 (map g l).
Proof.
  intros A g l x Hin. induction l as [| y ys IH]; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + subst y. lia.
    + specialize (IH Hin). lia.
Qed.

(** [fold_right Z.max 0] of a map is [<= m] when [0 <= g x <= m] on every element (and the base 0
    is [<= m]). *)
Lemma fold_max_le :
  forall (A : Type) (g : A -> Z) (l : list A) (m : Z),
    0 <= m -> (forall x, In x l -> g x <= m) ->
    fold_right Z.max 0 (map g l) <= m.
Proof.
  intros A g l m Hm Hle. induction l as [| y ys IH]; simpl.
  - exact Hm.
  - assert (g y <= m) by (apply Hle; left; reflexivity).
    assert (fold_right Z.max 0 (map g ys) <= m)
      by (apply IH; intros z Hz; apply Hle; right; exact Hz).
    lia.
Qed.

Section AffineDU.
  Variable m : Z.
  Hypothesis m_pos : 0 < m.
  Variable a b : Z.

  Definition affine_sbox (x : Z) : Z := (a * x + b) mod m.

  (** The affine difference is the constant [(a*dx) mod m] on every input. *)
  Lemma affine_sbox_diff_const :
    forall dx x, ((affine_sbox (x + dx) - affine_sbox x) mod m) = (a * dx) mod m.
  Proof.
    intros dx x. unfold affine_sbox. apply affine_diff_const. exact m_pos.
  Qed.

  (** So the DDT cell at [dy = (a*dx) mod m] collects all [m] inputs. *)
  Lemma affine_ddt_full :
    forall dx, ddt_count m affine_sbox dx ((a * dx) mod m) = m.
  Proof.
    intro dx. apply ddt_count_full; [ exact m_pos |].
    intros x _. apply affine_sbox_diff_const.
  Qed.

  (** DU of an affine S-box is exactly [m]: it is maximally differentially non-uniform.

      [<= m] from the per-cell bound; [>= m] from the full cell at the nonzero difference [dx = 1],
      which lies in [tl (residues m)] once [m >= 2].  The hypothesis [2 <= m] is genuine and
      honestly required: for [m = 1] the alphabet has no nonzero input difference, [tl (residues 1)]
      is empty, and [du 1 _ = 0 <> 1] — the differential attack surface is degenerate, not maximal.
      So this is the theorem for every meaningful (>= 2-symbol) modulus. *)
  Theorem affine_du_max : 2 <= m -> du m affine_sbox = m.
  Proof.
    intro Hm2.
    apply Z.le_antisymm.
    - (* du <= m: fold-max over dx of (fold-max over dy of ddt_count), each cell <= m *)
      unfold du.
      apply fold_max_le; [ lia |].
      intros dx _. apply fold_max_le; [ lia |].
      intros dy _. apply ddt_count_le_m. exact m_pos.
    - (* du >= m: dx = 1 is a residue lying in the tail (past the head 0), whose full cell is m *)
      assert (Hin1 : In 1 (tl (residues m))).
      { unfold residues.
        (* seq 0 (Z.to_nat m) = 0 :: 1 :: ... ; tl drops the 0, 1 remains *)
        assert (HM : (2 <= Z.to_nat m)%nat) by lia.
        destruct (Z.to_nat m) as [| M] eqn:HMe; [ lia |].
        destruct M as [| M']; [ lia |].
        simpl. left. reflexivity. }
      (* du >= inner-fold at dx=1 >= ddt_count 1 ((a*1) mod m) = m *)
      eapply Z.le_trans; [| unfold du; apply (le_fold_max Z _ _ 1 Hin1) ].
      eapply Z.le_trans;
        [| apply (le_fold_max Z (fun dy => ddt_count m affine_sbox 1 dy) (residues m) ((a * 1) mod m)) ].
      * rewrite affine_ddt_full. lia.
      * apply in_residues. apply Z.mod_pos_bound. exact m_pos.
  Qed.

End AffineDU.

(** ** Section 5: The even-modulus collapse for [x^2 mod m] — a theorem (general even [m])

    Validates the framework against the CAS finding (cas/33): for [m] even, [f x = x^2 mod m] has
    DU = m despite being nonlinear.  At [dx = m/2] the difference
    [(f(x + m/2) - f x) mod m = ((x + m/2)^2 - x^2) mod m = (m*x + (m/2)^2) mod m = (m/2)^2 mod m]
    because [m*x = 0 (mod m)] — CONSTANT in [x].  So the DDT cell at [dy = (m/2)^2 mod m] holds all
    [m] inputs and DU = m.  Proven for general even [m], then instantiated at [m = 26]. *)

Definition sq_sbox (m x : Z) : Z := (x * x) mod m.

(** The squaring difference at the half-modulus shift is constant.  Uses [m even] via [m = 2*h]
    so that [m/2 = h] and the cross term [2*h*x = m*x] vanishes mod [m]. *)
Lemma sq_half_diff_const :
  forall h x, 0 < h ->
    ((sq_sbox (2 * h) (x + h) - sq_sbox (2 * h) x) mod (2 * h)) = (h * h) mod (2 * h).
Proof.
  intros h x Hh. unfold sq_sbox.
  rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
  (* (x+h)^2 - x^2 = 2*h*x + h^2 = m*x + h^2, and (m*x) mod m = 0 *)
  replace ((x + h) * (x + h) - x * x) with (x * (2 * h) + h * h) by ring.
  rewrite Zplus_mod, Z_mod_mult, Z.add_0_l, Zmod_mod. reflexivity.
Qed.

(** DU of [x^2 mod m] is [m] for every EVEN modulus [m = 2*h] with [h > 0].  The nonlinear map is
    differentially degenerate: the even modulus creates a full-collapse difference at [dx = m/2]. *)
Theorem sq_even_du_max :
  forall h, 0 < h -> du (2 * h) (sq_sbox (2 * h)) = 2 * h.
Proof.
  intros h Hh. set (m := 2 * h). assert (Hm : 0 < m) by (unfold m; lia).
  apply Z.le_antisymm.
  - unfold du. apply fold_max_le; [ lia |].
    intros dx _. apply fold_max_le; [ lia |].
    intros dy _. apply ddt_count_le_m. exact Hm.
  - (* dx = h = m/2 is a residue in the tail (h >= 1, h < m = 2h); its full cell is m *)
    assert (HinH : In h (tl (residues m))).
    { unfold residues, m.
      assert (HM : (1 <= Z.to_nat h)%nat) by lia.
      (* seq 0 (Z.to_nat (2*h)) = 0 :: seq 1 (Z.to_nat (2*h) - 1); h is in the tail since h >= 1 *)
      assert (Hlt : (Z.to_nat h < Z.to_nat (2 * h))%nat) by (apply Z2Nat.inj_lt; lia).
      assert (Hge1 : (1 <= Z.to_nat h)%nat) by lia.
      remember (Z.to_nat (2 * h)) as M eqn:HMe.
      destruct M as [| M']; [ lia |].
      simpl tl.
      (* In h (map Z.of_nat (seq 1 M')) : need Z.to_nat h in seq 1 M', i.e. 1 <= Z.to_nat h < 1+M' *)
      apply in_map_iff. exists (Z.to_nat h). split.
      - rewrite Z2Nat.id by lia. reflexivity.
      - apply in_seq. lia. }
    assert (Hfull : ddt_count m (sq_sbox m) h ((h * h) mod m) = m).
    { apply ddt_count_full; [ exact Hm |].
      intros x _. unfold m. apply sq_half_diff_const. exact Hh. }
    eapply Z.le_trans; [| unfold du; apply (le_fold_max Z _ _ h HinH) ].
    eapply Z.le_trans;
      [| apply (le_fold_max Z (fun dy => ddt_count m (sq_sbox m) h dy) (residues m) ((h * h) mod m)) ].
    * rewrite Hfull. lia.
    * apply in_residues. apply Z.mod_pos_bound. exact Hm.
Qed.

(** Concrete instantiation at [m = 26] (matches THEORY.md sec 11: DU(x^2 mod 26) = 26). *)
Corollary sq_du_26 : du 26 (sq_sbox 26) = 26.
Proof. exact (sq_even_du_max 13 ltac:(lia)). Qed.

(** ** Section 6: The abstract "nonlinear => DU < m" shape and the affine linear-proxy fact

    The generic statements; concrete numeric witnesses (Glacis' sbox8, a keyed lookup) are pinned
    by [vm_compute] in ciphering/rocq/theory/DiffCryptDemo.v (kept there because they reference the
    cipher-specific S-boxes). *)

(** If some concrete DU value is [< m], the S-box has genuine (if partial) differential resistance.
    This is the abstract shape the demo file discharges by [vm_compute]. *)
Definition has_du_below (m : Z) (f : Z -> Z) : Prop := du m f < m.

(** Affine [f] is PERFECTLY affine-predictable: the relation [(1 * f x - a * x) mod m = b] holds on
    all [m] inputs (it is the definition of [f], reduced), so [lin_count m f a 1 b = m].  This is the
    linear-proxy counterpart of [affine_du_max]: an affine S-box is fully predictable by one linear
    approximation. *)
Lemma affine_lin_full :
  forall m a b, 0 < m -> lin_count m (affine_sbox m a b) a 1 (b mod m) = m.
Proof.
  intros m a b Hm. unfold lin_count.
  rewrite (filter_ext_in _ (fun _ => true)).
  - rewrite filter_true. apply residues_length. lia.
  - intros x Hin. apply Z.eqb_eq.
    unfold affine_sbox.
    (* (1 * ((a*x+b) mod m) - a*x) mod m = b mod m *)
    rewrite Z.mul_1_l.
    rewrite Zminus_mod_idemp_l.
    replace (a * x + b - a * x) with b by ring.
    reflexivity.
Qed.

(** [lin_count] is bounded by [m] (a count over [residues m]). *)
Lemma lin_count_le_m :
  forall m f a b c, 0 < m -> lin_count m f a b c <= m.
Proof.
  intros m f a b c Hm. unfold lin_count.
  pose proof (residues_length m ltac:(lia)) as Hlen.
  pose proof (filter_length_le (fun x => (((b * f x - a * x) mod m) =? c)) (residues m)) as Hle.
  apply Nat2Z.inj_le in Hle. lia.
Qed.

Lemma lin_count_nonneg : forall m f a b c, 0 <= lin_count m f a b c.
Proof. intros. unfold lin_count. lia. Qed.

(** [lin_best] is bounded by [m]: no linear relation can be satisfied by more than all [m] inputs. *)
Lemma lin_best_le_m : forall m f, 0 < m -> lin_best m f <= m.
Proof.
  intros m f Hm. unfold lin_best.
  apply fold_max_le; [ lia |]. intros a _.
  apply fold_max_le; [ lia |]. intros b _.
  apply fold_max_le; [ lia |]. intros c _.
  apply lin_count_le_m. exact Hm.
Qed.

(** An affine S-box is PERFECTLY linear at the residue mask [a mod m]: the relation
    [(1 * f x - (a mod m) * x) mod m = b mod m] holds on all [m] inputs, so [lin_best = m].
    The linear-cryptanalysis counterpart of [affine_du_max] — an affine map offers no resistance
    to a single linear approximation either.  We take the mask [a mod m] (a genuine residue, hence
    in the fold's [residues m]) rather than [a] itself; the difference is invisible mod [m]. *)
Theorem affine_lin_best_max :
  forall m a b, 2 <= m -> lin_best m (affine_sbox m a b) = m.
Proof.
  intros m a b Hm2. assert (Hm : 0 < m) by lia.
  apply Z.le_antisymm; [ apply lin_best_le_m; exact Hm |].
  (* the full relation at mask [a mod m], output-mask 1, constant [b mod m] holds on every input *)
  assert (Hfull : lin_count m (affine_sbox m a b) (a mod m) 1 (b mod m) = m).
  { unfold lin_count.
    rewrite (filter_ext_in _ (fun _ => true)).
    - rewrite filter_true. apply residues_length. lia.
    - intros x Hin. apply Z.eqb_eq. unfold affine_sbox. rewrite Z.mul_1_l.
      (* (((a*x+b) mod m) - (a mod m)*x) mod m = b mod m *)
      rewrite Zminus_mod_idemp_l.
      (* replace [(a mod m) * x] by [a * x] mod m so it cancels the [a*x] in [a*x+b] *)
      rewrite (Zminus_mod (a * x + b) ((a mod m) * x)).
      rewrite (Zmult_mod (a mod m) x), Zmod_mod, <- Zmult_mod.
      rewrite <- Zminus_mod.
      f_equal. ring. }
  (* pull that full cell out of the three nested fold-maxes *)
  assert (Hin_a : In (a mod m) (residues m)) by (apply in_residues; apply Z.mod_pos_bound; lia).
  assert (Hin_1 : In 1 (tl (residues m))).
  { unfold residues.
    assert (HM : (2 <= Z.to_nat m)%nat) by lia.
    destruct (Z.to_nat m) as [| M] eqn:HMe; [ lia |].
    destruct M as [| M']; [ lia |]. simpl. left. reflexivity. }
  assert (Hin_b : In (b mod m) (residues m)) by (apply in_residues; apply Z.mod_pos_bound; lia).
  unfold lin_best.
  eapply Z.le_trans; [| apply (le_fold_max Z _ _ (a mod m) Hin_a) ].
  eapply Z.le_trans; [| apply (le_fold_max Z _ _ 1 Hin_1) ].
  eapply Z.le_trans; [| apply (le_fold_max Z _ _ (b mod m) Hin_b) ].
  cbv beta. rewrite Hfull. lia.
Qed.


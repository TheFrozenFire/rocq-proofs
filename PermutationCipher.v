From Stdlib Require Import List.
From Stdlib Require Import Permutation.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Import ListNotations.

Open Scope nat_scope.

(** * PermutationCipher: the Sym(n)-on-positions layer for transposition ciphers

    A *transposition* cipher leaves every letter unchanged and only permutes their POSITIONS:
    encryption is [ct[j] = pt[sigma(j)]] for a bijection [sigma] on [{0,..,n-1}].  There is no
    alphabet, no modulus, no residue arithmetic — the letters are opaque and could be [Z], [nat],
    or any type.  This file is the reusable algebra of that action: gathering a list through an
    index list, the inverse index list, and the one theorem every transposition cipher's
    correctness reduces to — gather-by-[p] then gather-by-its-inverse is the identity.

    It is the transposition-side sibling of [CipherTheory] (which is the substitution side): the two
    only meet at the abstract "decrypt is a left inverse of encrypt" law.  A concrete cipher (e.g.
    the [ciphering] repo's [Columnar.v]) supplies its key-driven index-list constructor and gets
    round-trip correctness and multiset-preservation for free.

    NB: no [Set Default Proof Using] here — the [ApplyPerm]/[PermInverse] sections carry a default
    element [d] the proofs use, so a blanket "Type" would reject it (see [CipherTheory.v]'s header,
    and R115 in the harness footgun catalog). *)

(** ** Applying a permutation to a list by an index list

    [apply_perm d idx l] gathers [l] through [idx]: output position [j] holds [l] at index
    [nth j idx].  When [idx] is a permutation of [{0,..,length l - 1}] this is an element of Sym(n)
    acting on the list.  Letters have an arbitrary type [A]; nothing about an alphabet is assumed. *)

Section ApplyPerm.
  Context {A : Type}.
  Variable d : A.   (** default; never consulted on in-range indices *)

  Definition apply_perm (idx : list nat) (l : list A) : list A :=
    List.map (fun i => nth i l d) idx.

  Lemma apply_perm_length : forall idx l, length (apply_perm idx l) = length idx.
  Proof. intros idx l. unfold apply_perm. apply List.length_map. Qed.

  (** The read-out at output position [j] is the input at [nth j idx]. *)
  Lemma apply_perm_nth :
    forall idx l j,
      j < length idx ->
      nth j (apply_perm idx l) d = nth (nth j idx 0) l d.
  Proof.
    intros idx l j Hj. unfold apply_perm.
    rewrite (nth_indep (List.map (fun i => nth i l d) idx) d (nth 0 l d))
      by (rewrite List.length_map; exact Hj).
    exact (List.map_nth (fun i => nth i l d) idx 0 j).
  Qed.

End ApplyPerm.

(** A list [idx] is a *permutation index* of [n] when it has length [n] and every entry is a valid
    position [< n]. *)
Definition indices_ok (idx : list nat) (n : nat) : Prop :=
  length idx = n /\ (forall j, j < n -> nth j idx 0 < n).

(** [is_inverse_index p inv n] says [inv] undoes [p] as index lists on [{0,..,n-1}]: reading [p] at
    [inv j] gives back [j].  That single equation is the engine of round-trip correctness. *)
Definition is_inverse_index (p inv : list nat) (n : nat) : Prop :=
  forall j, j < n -> nth (nth j inv 0) p 0 = j.

(** ** The heart: gather by [p], then gather by its inverse [inv], is the identity.

    [apply_perm inv (apply_perm p l) = l] — proven cipher-agnostically for lists of any type.
    Every transposition cipher's correctness is a corollary of this one lemma. *)
Section PermInverse.
  Context {A : Type}.
  Variable d : A.

  Lemma apply_perm_inverse :
    forall (p inv : list nat) (l : list A) (n : nat),
      length l = n ->
      indices_ok p n ->
      indices_ok inv n ->
      is_inverse_index p inv n ->
      apply_perm d inv (apply_perm d p l) = l.
  Proof.
    intros p inv l n Hl [Hpl _] [Hinvl Hinvr] Hinverse.
    apply (nth_ext _ _ d d).
    - rewrite apply_perm_length, Hinvl. symmetry; exact Hl.
    - intros j Hj.
      rewrite apply_perm_length, Hinvl in Hj.
      rewrite apply_perm_nth by (rewrite Hinvl; exact Hj).
      assert (Hidx : nth j inv 0 < n) by (apply Hinvr; exact Hj).
      rewrite apply_perm_nth by (rewrite Hpl; exact Hidx).
      rewrite Hinverse by exact Hj.
      reflexivity.
  Qed.

End PermInverse.

(** ** Constructing the inverse index list

    Given a permutation index list [p], build its inverse by recording, for each target position
    [j], where [j] sits inside [p].  [find_first] is the lookup; [inv_index] tabulates it over
    [{0,..,n-1}].  We discharge [indices_ok] and [is_inverse_index] from a clean "[p] is a
    permutation of [{0,..,n-1}]" bundle: length, no duplicates, full coverage. *)

Fixpoint find_first (x : nat) (l : list nat) : nat :=
  match l with
  | []      => 0
  | y :: ys => if Nat.eqb y x then 0 else S (find_first x ys)
  end.

Lemma find_first_bound :
  forall x l, In x l -> find_first x l < length l.
Proof.
  intros x l. induction l as [| y ys IH]; intro Hin.
  - inversion Hin.
  - simpl. destruct (Nat.eqb y x) eqn:Hy.
    + lia.
    + apply Nat.eqb_neq in Hy. simpl in Hin.
      destruct Hin as [Heq | Hin']; [ subst; contradiction |].
      specialize (IH Hin'). lia.
Qed.

Lemma find_first_correct :
  forall x l, In x l -> nth (find_first x l) l 0 = x.
Proof.
  intros x l. induction l as [| y ys IH]; intro Hin.
  - inversion Hin.
  - simpl. destruct (Nat.eqb y x) eqn:Hy.
    + apply Nat.eqb_eq in Hy. exact Hy.
    + apply Nat.eqb_neq in Hy. simpl in Hin.
      destruct Hin as [Heq | Hin']; [ subst; contradiction |].
      apply IH. exact Hin'.
Qed.

Definition inv_index (p : list nat) (n : nat) : list nat :=
  List.map (fun j => find_first j p) (seq 0 n).

Lemma inv_index_length : forall p n, length (inv_index p n) = n.
Proof.
  intros p n. unfold inv_index. rewrite List.length_map, List.length_seq. reflexivity.
Qed.

Lemma inv_index_nth :
  forall p n j, j < n -> nth j (inv_index p n) 0 = find_first j p.
Proof.
  intros p n j Hj. unfold inv_index.
  rewrite (nth_indep (List.map (fun k => find_first k p) (seq 0 n)) 0
                     ((fun k => find_first k p) 0))
    by (rewrite List.length_map, List.length_seq; exact Hj).
  rewrite (List.map_nth (fun k => find_first k p) (seq 0 n) 0 j).
  rewrite seq_nth by exact Hj. reflexivity.
Qed.

(** The reusable permutation bundle: [p] realizes an element of Sym(n). *)
Definition is_perm (p : list nat) (n : nat) : Prop :=
  length p = n /\ NoDup p /\ (forall j, j < n -> In j p).

(** Coverage from injectivity: a duplicate-free length-[n] list whose entries are all [< n]
    already covers every position [< n] (pigeonhole).  This is the reusable shortcut for proving
    [is_perm] of a read-out index list — establish NoDup + length + in-range, and full coverage
    (the surjectivity half) comes for free, instead of re-deriving it per cipher by a mod/div
    decode.  Used by the grille and columnar constructions. *)
Lemma nodup_full_covers :
  forall (l : list nat) (n : nat),
    NoDup l -> length l = n -> (forall x, In x l -> x < n) ->
    forall j, j < n -> In j l.
Proof.
  intros l n Hnd Hlen Hbound j Hj.
  assert (Hincl_l_seq : incl l (seq 0 n)).
  { intros x Hx. apply in_seq. split; [ lia | apply Hbound; exact Hx ]. }
  assert (Hincl_seq_l : incl (seq 0 n) l).
  { apply NoDup_length_incl with (l := l).
    - exact Hnd.
    - rewrite length_seq, Hlen. lia.
    - exact Hincl_l_seq. }
  apply Hincl_seq_l. apply in_seq. lia.
Qed.

Lemma is_perm_indices_ok :
  forall p n, is_perm p n -> indices_ok p n.
Proof.
  intros p n (Hlen & _ & Hcov). split; [ exact Hlen |].
  intros j Hj.
  assert (Hin : In (nth j p 0) p) by (apply nth_In; rewrite Hlen; exact Hj).
  assert (Hincl : incl (seq 0 n) p).
  { intros k Hk. apply Hcov. apply in_seq in Hk. lia. }
  assert (Hperm : forall x, In x p -> x < n).
  { apply NoDup_length_incl with (l' := p) in Hincl.
    - intros x Hxin.
      assert (Hin2 : In x (seq 0 n)) by (apply Hincl; exact Hxin).
      apply in_seq in Hin2. lia.
    - apply seq_NoDup.
    - rewrite length_seq, Hlen. reflexivity. }
  apply Hperm. exact Hin.
Qed.

Lemma inv_index_is_perm_inverse :
  forall p n, is_perm p n ->
    indices_ok (inv_index p n) n /\ is_inverse_index p (inv_index p n) n.
Proof.
  intros p n Hperm. destruct Hperm as (Hlen & Hnd & Hcov).
  split.
  - split; [ apply inv_index_length |].
    intros j Hj. rewrite inv_index_nth by exact Hj.
    rewrite <- Hlen. apply find_first_bound. apply Hcov. exact Hj.
  - intros j Hj. rewrite inv_index_nth by exact Hj.
    apply find_first_correct. apply Hcov. exact Hj.
Qed.

(** Master round-trip for any permutation index list: gathering by [p] then by its computed
    inverse restores the list.  This is the cipher-agnostic correctness of *every* keyed
    transposition; a concrete columnar/rail-fence/route/grille cipher is one instance. *)
Theorem perm_index_roundtrip :
  forall {A : Type} (d : A) (p : list nat) (l : list A) (n : nat),
    length l = n -> is_perm p n ->
    apply_perm d (inv_index p n) (apply_perm d p l) = l.
Proof.
  intros A d p l n Hl Hperm.
  destruct (inv_index_is_perm_inverse p n Hperm) as [Hok Hinv].
  apply (apply_perm_inverse d p (inv_index p n) l n).
  - exact Hl.
  - apply is_perm_indices_ok. exact Hperm.
  - exact Hok.
  - exact Hinv.
Qed.

(** Gathering a list through a permutation of its position set yields a [Permutation] of it —
    the multiset of elements is preserved.  This is the transposition class's defining property
    (a frequency count is blind to it), reusable by every transposition cipher. *)
Theorem apply_perm_is_permutation :
  forall {A : Type} (d : A) (p : list nat) (l : list A) (n : nat),
    length l = n -> is_perm p n ->
    Permutation (apply_perm d p l) l.
Proof.
  intros A d p l n Hl Hperm.
  destruct Hperm as (Hidxlen & Hidxnd & Hidxcov).
  unfold apply_perm.
  assert (Hpidx : Permutation p (seq 0 n)).
  { apply NoDup_Permutation_bis; [ exact Hidxnd | | ].
    - rewrite length_seq, Hidxlen. apply Nat.le_refl.
    - intros x Hx.
      assert (Hxb : x < n).
      { pose proof (is_perm_indices_ok p n (conj Hidxlen (conj Hidxnd Hidxcov))) as [_ Hb].
        apply In_nth with (d := 0) in Hx. destruct Hx as [k [Hk Hnthk]].
        rewrite Hidxlen in Hk. specialize (Hb k Hk). rewrite Hnthk in Hb. exact Hb. }
      apply in_seq. lia. }
  rewrite (Permutation_map (fun i => nth i l d) Hpidx).
  replace (List.map (fun i => nth i l d) (seq 0 n)) with l.
  - apply Permutation_refl.
  - apply nth_ext with (d := d) (d' := d).
    + rewrite List.length_map, length_seq. lia.
    + intros k Hk.
      rewrite (nth_indep (List.map (fun i => nth i l d) (seq 0 n)) d ((fun i => nth i l d) 0))
        by (rewrite List.length_map, length_seq; rewrite Hl in Hk; exact Hk).
      rewrite (List.map_nth (fun i => nth i l d) (seq 0 n) 0 k).
      rewrite seq_nth by (rewrite Hl in Hk; exact Hk). reflexivity.
Qed.

module
public import Ramsey.Unary.Packing

@[expose] public section
/-! # Pruning disjoint pools under a uniform packing hypothesis

A record at a pool is a small set of retired vertices with too few
common neighbors in the remaining pool. Records are indexed, so the
empty set is allowed even when repeated. Maximize the number of records
over all pools, keeping fewer than t at each pool. Any new failure at a
large pool would yield either another record or a forbidden packing.
-/

noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary

variable {V I : Type} {R : V → V → Prop} {k a t w D n : ℕ}
variable {P Z Z' W : Finset V}

private lemma common_spec {v : V} (h : v ∈ common R P W) :
    v ∈ P ∧ ∀ u ∈ W, R v u := mem_filter.mp h

private lemma common_mono {U U' : Finset V} (hu : U ⊆ U') :
    common R U W ⊆ common R U' W := by
  intro x hx
  obtain ⟨h, hr⟩ := common_spec hx
  exact mem_filter.mpr ⟨hu h, hr⟩

private def records (R : V → V → Prop) (P Z : Finset V) (w D n : ℕ) : Prop :=
  ∃ Y : Fin n → Finset V,
    (∀ j, (Y j).card ≤ w ∧ Y j ⊆ Z ∧ (common R (P \ Z) (Y j)).card < D) ∧
    ∀ i j, i ≠ j → Disjoint (Y i) (Y j)

private lemma records_zero : records R P Z w D 0 :=
  ⟨Fin.elim0, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩

private lemma records_mono (h : records R P Z w D n) (hz : Z ⊆ Z') :
    records R P Z' w D n := by
  obtain ⟨Y, hy, hd⟩ := h
  refine ⟨Y, fun j => ⟨(hy j).1, (hy j).2.1.trans hz, ?_⟩, hd⟩
  exact (card_le_card (common_mono (sdiff_subset_sdiff_right P hz))).trans_lt (hy j).2.2

private lemma records_insert (h : records R P Z w D n) (hw : W.card ≤ w)
    (hd : Disjoint W Z) (bad : (common R (P \ (Z ∪ W)) W).card < D) :
    records R P (Z ∪ W) w D (n+1) := by
  obtain ⟨Y, hy, hp⟩ := h
  have hd' (j : Fin n) : Disjoint W (Y j) := hd.mono_right (hy j).2.1
  refine ⟨Fin.cons W Y, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact ⟨hw, subset_union_right, bad⟩
    | succ j =>
      rw [Fin.cons_succ]
      refine ⟨(hy j).1, (hy j).2.1.trans subset_union_left, ?_⟩
      exact (card_le_card (common_mono (sdiff_subset_sdiff_right P subset_union_left))).trans_lt
        (hy j).2.2
  · intro i j hne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (hne rfl)
    · rw [Fin.cons_zero, Fin.cons_succ]
      exact hd' _
    · rw [Fin.cons_succ, Fin.cons_zero]
      exact (hd' _).symm
    · rw [Fin.cons_succ, Fin.cons_succ]
      exact hp _ _ fun he => hne (congrArg Fin.succ he)

/-- A pool that still has `a` vertices cannot have `t` disjoint records. -/
private lemma no_full_records (pack : Packed R a t w D) (hs : a ≤ (P \ Z).card)
    (h : records R P Z w D t) : False := by
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq hs
  obtain ⟨Y, hy, hd⟩ := h
  have dis (j : Fin t) : Disjoint U (Y j) := by
    exact disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp (hu hx)).2 ((hy j).2.1 hx')
  obtain ⟨j, hj⟩ := pack U hc Y (fun j => (hy j).1) dis hd
  exact (hy j).2.2.not_ge (hj.trans (card_le_card (common_mono hu)))

private lemma room_after (hw : w ≤ a) (hs : 2*a ≤ (P \ Z).card) (hc : W.card ≤ w) :
    a ≤ (P \ (Z ∪ W)).card := by
  have eq : P \ (Z ∪ W) = (P \ Z) \ W := by
    ext x
    simp only [mem_sdiff, mem_union, not_or, and_assoc]
  rw [eq]
  have loss : ((P \ Z) ∩ W).card ≤ w := (card_le_card inter_subset_right).trans hc
  have := card_sdiff_add_card_inter (P \ Z) W
  omega

variable [Fintype I]

private def count (m : I → Fin t) : ℕ := ∑ i, (m i).val

private lemma count_update [DecidableEq I] {m : I → Fin t} {i : I}
    (h : (m i).val + 1 < t) :
    count (Function.update m i ⟨(m i).val+1,h⟩) = count m + 1 := by
  unfold count
  trans ∑ j, ((m j).val + if j = i then 1 else 0)
  · refine sum_congr rfl fun j _ => ?_
    by_cases he : j = i
    · subst j
      simp
    · simp [he]
  · rw [sum_add_distrib]
    simp

/-- Every sufficiently large residual pool answers every small test
outside Z, with witnesses outside both Z and the test set. -/
private theorem maximal_records [Fintype V] (ht : 1 ≤ t) (hw : w ≤ a)
    (pack : Packed R a t w D) (B : I → Finset V) :
    ∃ Z : Finset V, Z.card ≤ Fintype.card I * t * w ∧
      ∀ i, 2*a ≤ (B i \ Z).card → ∀ W : Finset V, W.card ≤ w → Disjoint W Z →
        D ≤ (common R (B i \ (Z ∪ W)) W).card := by
  let states : Finset (Finset V × (I → Fin t)) :=
    univ.filter fun p => p.1.card ≤ count p.2 * w ∧
      ∀ i, records R (B i) p.1 w D (p.2 i).val
  have init : states.Nonempty :=
    ⟨(∅, fun _ => ⟨0, ht⟩), mem_filter.mpr ⟨mem_univ _, by simp, fun _ => records_zero⟩⟩
  obtain ⟨⟨Z, m⟩, hz, hmax⟩ := exists_max_image states (fun p => count p.2) init
  obtain ⟨_, hsize, hrec⟩ := mem_filter.mp hz
  have bound : count m ≤ Fintype.card I * t := by
    calc
      _ ≤ ∑ _i : I, t := sum_le_sum fun i _ => (m i).isLt.le
      _ = _ := by simp
  refine ⟨Z, hsize.trans (Nat.mul_le_mul_right w bound), ?_⟩
  intro i hi W hc hd
  by_contra! bad
  have more := records_insert (hrec i) hc hd bad
  have room : (m i).val + 1 < t := by
    have hle : (m i).val + 1 ≤ t := (m i).isLt
    refine lt_of_le_of_ne hle fun he => ?_
    exact no_full_records pack (room_after hw hi hc) (he ▸ more)
  let m' := Function.update m i ⟨(m i).val + 1, room⟩
  have next : count m' = count m + 1 := count_update room
  have step : (Z ∪ W, m') ∈ states := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · change (Z ∪ W).card ≤ count m' * w
      rw [next, Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hsize hc)
    · intro j
      change records R (B j) (Z ∪ W) w D (m' j).val
      by_cases he : j = i
      · subst j
        simpa only [m', Function.update_self] using more
      · rw [show m' j = m j from Function.update_of_ne he _ _]
        exact records_mono (hrec j) subset_union_left
  have impossible : count m' ≤ count m := hmax _ step
  rw [next] at impossible
  exact Nat.not_succ_le_self _ impossible

/-- Each undersized pool accounts for at least `a` distinct deletions.
Retain `k` of the other pools in their original order. -/
private lemma choose_pools (ha : 1 ≤ a) (B : Fin (2*k) → Finset V)
    (hs : ∀ i, 3*a ≤ (B i).card) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hz : Z.card ≤ k*a) :
    ∃ f : Fin k ↪o Fin (2*k), ∀ i, 2*a ≤ (B (f i) \ Z).card := by
  let good := fun i => 2*a ≤ (B i \ Z).card
  let small := univ.filter fun i => ¬ good i
  have deleted : ∀ i ∈ small, a ≤ (B i ∩ Z).card := by
    intro i hi
    have h : ¬ 2*a ≤ (B i \ Z).card := (mem_filter.mp hi).2
    have hsum := card_sdiff_add_card_inter (B i) Z
    have hsize := hs i
    omega
  have pair : (small : Set (Fin (2*k))).PairwiseDisjoint (fun i => B i ∩ Z) := by
    intro i _ j _ hij
    exact (hd i j hij).mono inter_subset_left inter_subset_left
  have sub : (small.biUnion fun i => B i ∩ Z) ⊆ Z := by
    intro v hv
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hi).2
  have bound : small.card * a ≤ k*a := by
    calc
      _ = ∑ _i ∈ small, a := by simp
      _ ≤ ∑ i ∈ small, (B i ∩ Z).card := sum_le_sum deleted
      _ = (small.biUnion fun i => B i ∩ Z).card := (card_biUnion pair).symm
      _ ≤ Z.card := card_le_card sub
      _ ≤ _ := hz
  have enough : k ≤ (univ.filter good).card := by
    have h := Nat.le_of_mul_le_mul_right bound ha
    have eq : (univ.filter good).card + small.card = 2*k := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := univ) good)
    omega
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq enough
  exact ⟨T.orderEmbOfFin hcard, fun i => (mem_filter.mp (hT (T.orderEmbOfFin_mem hcard i))).2⟩

/-- Retire at most `k*a` vertices and keep `k` ordered pools. The test set
may contain retired vertices. Filling edges incident to those vertices
lets us apply the residual estimate to the remaining part of the test. -/
theorem prune {V : Type} [Fintype V] {R : V → V → Prop} {k a t w D : ℕ}
    (ht : 1 ≤ t) (ha : 1 ≤ a) (hw : 2*(w*t) ≤ a) (pack : Packed R a t w D)
    (B : Fin (2*k) → Finset V) (hs : ∀ i, 3*a ≤ (B i).card)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ Z : Finset V, ∃ f : Fin k ↪o Fin (2*k),
      Many (fill R Z) (fun (i : Fin k) v => v ∈ B (f i) ∧ v ∉ Z) w D := by
  have hwa : w ≤ a := by
    have h : w ≤ w*t := by simpa using Nat.mul_le_mul_left w ht
    omega
  obtain ⟨Z, hz, hgood⟩ := maximal_records ht hwa pack B
  have hsize : Z.card ≤ k*a := calc
    _ ≤ Fintype.card (Fin (2*k)) * t * w := hz
    _ = k * (2*(w*t)) := by rw [Fintype.card_fin]; ring
    _ ≤ _ := Nat.mul_le_mul_left k hw
  obtain ⟨f, hf⟩ := choose_pools ha B hs hd hsize
  refine ⟨Z, f, ?_⟩
  intro i W hc
  have hdis : Disjoint (W \ Z) Z := disjoint_left.mpr fun _ hu => (mem_sdiff.mp hu).2
  have h := hgood (f i) (hf i) (W \ Z) ((card_le_card sdiff_subset).trans hc) hdis
  refine ⟨_, h, ?_⟩
  intro v hv
  obtain ⟨hm, hr⟩ := common_spec hv
  obtain ⟨hb, hz'⟩ := mem_sdiff.mp hm
  have hn : v ∉ Z := fun h => hz' (mem_union.mpr (Or.inl h))
  refine ⟨⟨hb, hn⟩, fun u hu => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact hz' (mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hu, hn⟩)))
  · by_cases h : u ∈ Z
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hr u (mem_sdiff.mpr ⟨hu,h⟩)))

end Ramsey.Unary

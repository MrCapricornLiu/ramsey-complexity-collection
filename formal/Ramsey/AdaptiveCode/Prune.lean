module
public import Ramsey.Evaluate

/-! # Restriction to a prescribed number of columns at large distance

For a finite family of columns, peel off D disjoint spanning sets, each
spanning all columns available at the start of that step. After fewer than
D erasures, some entire spanning set survives and spans the unused columns.
A minimum-rank choice of the starting pool ensures that the unused columns
still span the pool itself. Padding the peeled sets then gives an exact
cardinality restriction. The field need not be finite.
-/

@[expose] public section
noncomputable section
open Finset Module Submodule
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {J : Type} {D X : ℕ}

section Columns

variable (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V]

/-- Column space on a set of labels, allowing repeated or zero columns. -/
def columnSpace (p : J → V) (S : Finset J) : Submodule F V :=
  span F (p '' (S : Set J))

private theorem columnSpace_mono (p : J → V) {A B : Finset J} (h : A ⊆ B) :
    columnSpace F p A ≤ columnSpace F p B :=
  span_mono (Set.image_mono (show (↑A : Set J) ⊆ ↑B from h))

variable [Fintype J] [FiniteDimensional F V]

private theorem spanning_set (p : J → V) (S : Finset J) :
    ∃ B ⊆ S, B.card ≤ finrank F V ∧ columnSpace F p S ≤ columnSpace F p B := by
  obtain ⟨b, hb, _, hs, hi⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F p) (Set.empty_subset (S : Set J))
  refine ⟨b.toFinset, Set.toFinset_subset.mpr hb, ?_, ?_⟩
  · rw [Set.toFinset_card]
    exact LinearIndependent.fintype_card_le_finrank hi
  · unfold columnSpace
    rw [Set.coe_toFinset]
    exact span_le.mpr hs

/-- Peeling does not assume that the ranks of the successive pools agree. -/
private theorem peel (p : J → V) (S : Finset J) (d : ℕ) :
    ∃ A ⊆ S, A.card ≤ finrank F V * d ∧ ∀ Z : Finset J, Z.card < d →
      columnSpace F p (S \ A) ≤ columnSpace F p (A \ Z) := by
  induction d generalizing S with
  | zero => exact ⟨∅, empty_subset _, by simp, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ d ih =>
    obtain ⟨B, hB, hb, hs⟩ := spanning_set F p S
    obtain ⟨A, hA, ha, hr⟩ := ih (S \ B)
    refine ⟨B ∪ A, union_subset hB (hA.trans sdiff_subset), ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le _ _).trans ((Nat.add_le_add hb ha).trans_eq (Nat.add_comm _ _))
    intro Z hz
    by_cases hit : ∃ j ∈ B, j ∈ Z
    · obtain ⟨j, hj, hjz⟩ := hit
      have hcard : (Z.erase j).card < d := by
        have := card_erase_add_one hjz
        omega
      have left : S \ (B ∪ A) ⊆ (S \ B) \ A := by grind
      have right : A \ Z.erase j ⊆ (B ∪ A) \ Z := by
        intro k hk
        obtain ⟨hkA, hkZ⟩ := mem_sdiff.mp hk
        have hne : k ≠ j := fun e => (mem_sdiff.mp (hA hkA)).2 (e.symm ▸ hj)
        exact mem_sdiff.mpr ⟨mem_union_right _ hkA, fun h => hkZ (mem_erase.mpr ⟨hne, h⟩)⟩
      exact (columnSpace_mono F p left).trans
        ((hr _ hcard).trans (columnSpace_mono F p right))
    · have right : B ⊆ (B ∪ A) \ Z := fun j hj =>
        mem_sdiff.mpr ⟨mem_union_left _ hj, fun h => hit ⟨j, hj, h⟩⟩
      exact (columnSpace_mono F p sdiff_subset).trans (hs.trans (columnSpace_mono F p right))

/-- The initial pool has room for one batch of at most rD columns per
possible rank drop, in addition to the X columns requested. -/
theorem prune_columns (p : J → V) (fit : finrank F V * D ≤ X)
    (room : X + finrank F V * (finrank F V * D) ≤ Fintype.card J) :
    ∃ S : Finset J, S.card = X ∧ ∀ Z : Finset J, Z.card < D →
      columnSpace F p (S \ Z) = columnSpace F p S := by
  let r (T : Finset J) := finrank F (columnSpace F p T)
  let b := finrank F V * D
  let pools := univ.filter fun T : Finset J => X + r T * b ≤ T.card
  have hp : univ ∈ pools := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [card_univ]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right b (Submodule.finrank_le _)) X).trans room
  obtain ⟨T, ht, hmin⟩ := exists_min_image pools r ⟨_, hp⟩
  have ht' : X + r T * b ≤ T.card := (mem_filter.mp ht).2
  obtain ⟨A, hA, ha, hs⟩ := peel F p T D
  have he : columnSpace F p (T \ A) = columnSpace F p T := by
    apply Submodule.eq_of_le_of_finrank_le (columnSpace_mono F p sdiff_subset)
    change r T ≤ r (T \ A)
    by_contra! drop
    have h : (r (T \ A) + 1) * b ≤ r T * b := Nat.mul_le_mul_right b drop
    rw [Nat.succ_mul] at h
    have hc := card_sdiff_add_card_eq_card hA
    have hab : A.card ≤ b := ha
    have hpool : T \ A ∈ pools := mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact drop.not_ge (hmin _ hpool)
  obtain ⟨S, hAS, hST, hsize⟩ :=
    exists_subsuperset_card_eq hA (ha.trans fit) (show X ≤ T.card by omega)
  refine ⟨S, hsize, fun Z hz => le_antisymm (columnSpace_mono F p sdiff_subset) ?_⟩
  calc
    columnSpace F p S ≤ columnSpace F p T := columnSpace_mono F p hST
    _ = columnSpace F p (T \ A) := he.symm
    _ ≤ columnSpace F p (A \ Z) := hs Z hz
    _ ≤ columnSpace F p (S \ Z) := columnSpace_mono F p (sdiff_subset_sdiff_left Z hAS)

end Columns

variable {I F : Type} [Field F] [Fintype I]

/-- Every row combination that is nonzero on S has weight at least D there. -/
def RowDistance (G : I → J → F) (S : Finset J) (D : ℕ) : Prop :=
  ∀ a : I → F, (∃ x ∈ S, ∑ i, a i * G i x ≠ 0) →
    D ≤ #{x ∈ S | ∑ i, a i * G i x ≠ 0}

/-- Actual matrix rank on the restricted column set. -/
def columnRank (G : I → J → F) (S : Finset J) : ℕ :=
  (Matrix.of (fun i (x : S) => G i x)).rank

omit [Fintype I] in
private theorem columnRank_eq (G : I → J → F) (S : Finset J) :
    columnRank G S = finrank F (columnSpace F (fun x i => G i x) S) := by
  have he : Set.range (Matrix.of (fun i (x : S) => G i x)).col =
      (fun x i => G i x) '' (S : Set J) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [columnRank, Matrix.rank_eq_finrank_span_cols, he]
  rfl

/-- Rank queries alone decide the distance condition, uniformly over fields. -/
theorem rowDistance_iff_rank (G : I → J → F) (S : Finset J) (D : ℕ) :
    RowDistance G S D ↔ ∀ Z : Finset J, Z.card < D →
      columnRank G (S \ Z) = columnRank G S := by
  let p := fun x i => G i x
  simp_rw [columnRank_eq]
  constructor
  · intro h Z hz
    suffices he : columnSpace F p (S \ Z) = columnSpace F p S by
      exact congrArg (fun W : Submodule F (I → F) => finrank F W) he
    apply le_antisymm (columnSpace_mono F p sdiff_subset)
    apply span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    by_contra bad
    obtain ⟨f, hn, hk⟩ := Submodule.exists_le_ker_of_notMem bad
    obtain ⟨a, rfl⟩ := (dotProductEquiv F I).surjective f
    apply hz.not_ge
    refine (h a ⟨x, hx, hn⟩).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hys, hyne⟩ := mem_filter.mp hy
    by_contra hyz
    exact hyne (hk (subset_span ⟨y, mem_sdiff.mpr ⟨hys, hyz⟩, rfl⟩))
  · intro h a ha
    obtain ⟨x, hx, hn⟩ := ha
    by_contra! small
    let Z := S.filter fun y => ∑ i, a i * G i y ≠ 0
    have he : columnSpace F p (S \ Z) = columnSpace F p S :=
      Submodule.eq_of_le_of_finrank_eq (columnSpace_mono F p sdiff_subset) (h Z small)
    have hk : columnSpace F p (S \ Z) ≤ LinearMap.ker (dotProductEquiv F I a) := by
      apply span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hys, hyz⟩ := mem_sdiff.mp hy
      exact not_ne_iff.mp fun hne => hyz (mem_filter.mpr ⟨hys, hne⟩)
    rw [he] at hk
    exact hn (hk (subset_span ⟨x, hx, rfl⟩))

/-- Choose exactly X labels out of 2X. Neither a nonzero row nor positive
distance is required for the selection theorem. -/
theorem prune [Fintype J] (G : I → J → F) (hJ : Fintype.card J = 2*X)
    (hX : (Fintype.card I + 1) * Fintype.card I * D ≤ X) :
    ∃ S : Finset J, S.card = X ∧ RowDistance G S D := by
  rw [Nat.mul_assoc, Nat.succ_mul] at hX
  have fit : finrank F (I → F) * D ≤ X := by rw [finrank_pi]; omega
  have room : X + finrank F (I → F) * (finrank F (I → F) * D) ≤ Fintype.card J := by
    rw [hJ, finrank_pi]
    omega
  obtain ⟨S, hs, he⟩ := prune_columns F (fun x i => G i x) fit room
  refine ⟨S, hs, (rowDistance_iff_rank G S D).mpr ?_⟩
  intro Z hz
  rw [columnRank_eq, columnRank_eq, he Z hz]

/-- Relabel the selected coordinates before applying the detection theorem. -/
theorem RowDistance.distance {G : I → J → F} {S : Finset J} (h : RowDistance G S D)
    {K : Type} (e : K ≃ S) :
    Distance (span F (Set.range (fun i (x : K) => G i (e x)))) D := by
  intro Z hz u hu hvan
  obtain ⟨a, he⟩ := (mem_span_range_iff_exists_fun F).mp hu
  have ha (x : K) : (∑ i, a i * G i (e x)) = u x := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he x
  funext x
  change u x = 0
  by_contra hn
  have hw := h a ⟨e x, (e x).2, by rw [ha]; exact hn⟩
  have sub : S.filter (fun y => ∑ i, a i * G i y ≠ 0) ⊆ Z.image (fun v => (e v).val) := by
    intro y hy
    obtain ⟨hys, hyne⟩ := mem_filter.mp hy
    obtain ⟨v, hv⟩ := e.surjective ⟨y, hys⟩
    have hyv : (e v).val = y := congrArg Subtype.val hv
    refine mem_image.mpr ⟨v, ?_, hyv⟩
    by_contra hvz
    exact hyne (by rw [← hyv, ha]; exact hvan v hvz)
  exact hz.not_ge (hw.trans ((card_le_card sub).trans card_image_le))

end Ramsey.AdaptiveCode

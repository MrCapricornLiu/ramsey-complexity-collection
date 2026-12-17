module
public import Ramsey.Triangular.Weight
public import Ramsey.LayerRank.Linear
public import Ramsey.ColourLoad.Colour

/-! # Locality and monotonicity of the cut deficit -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
open LayerRank (nullity_congr nullity_mono)

variable {I : Type} [LinearOrder I] {t r : ℕ}
  {J S : Finset I} {x y : Labels I t r}

theorem same_free (h : ∀ i ∈ S, x i = y i) (hx : free x S) : free y S := by
  intro l i hi j hj hij
  unfold row col
  rw [← h i hi,← h j hj]
  exact hx l i hi j hj hij

omit [LinearOrder I] in
theorem same_row (h : ∀ i ∈ S, x i = y i) (l : Fin r) :
    nullity (row x l) S = nullity (row y l) S :=
  nullity_congr (fun i hi => by rw [row,row,h i hi])

omit [LinearOrder I] in
theorem same_col (h : ∀ i ∈ S, x i = y i) (l : Fin r) :
    nullity (col x l) S = nullity (col y l) S :=
  nullity_congr (fun i hi => by rw [col,col,h i hi])

omit [LinearOrder I] in
theorem same_regular (h : ∀ i ∈ S, x i = y i) (hx : regular x S) : regular y S := by
  unfold regular at *
  convert hx using 1
  apply sum_congr rfl
  intro l _
  rw [same_row h, same_col h]

omit [LinearOrder I] in
theorem same_g (h : ∀ i ∈ S, x i = y i) : g x S = g y S := by
  apply sum_congr rfl
  intro l _
  rw [same_row h, same_col h]

theorem extend_cut (h : J ⊆ S) {P : Finset I} (hp : P ∈ prefixes J) :
    ∃ Q ∈ prefixes S, P ⊆ Q ∧ J \ P ⊆ S \ Q := by
  let Q := S.filter (fun i => ∃ j ∈ P, i ≤ j)
  obtain ⟨hP,hp⟩ := mem_filter.mp hp
  have hj := mem_powerset.mp hP
  refine ⟨Q,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩,?_,?_⟩
  · intro i hi j hS hji
    obtain ⟨k,hk,hik⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨hS,k,hk,hji.le.trans hik⟩
  · intro i hi
    exact mem_filter.mpr ⟨h (hj hi),i,hi,le_rfl⟩
  · intro i hi
    obtain ⟨hJ,hno⟩ := Finset.mem_sdiff.mp hi
    apply Finset.mem_sdiff.mpr
    refine ⟨h hJ,fun he => hno ?_⟩
    obtain ⟨k,hk,hik⟩ := (mem_filter.mp he).2
    rcases hik.eq_or_lt with h'|h'
    · exact h' ▸ hk
    · exact hp k hk i hJ h'

theorem Z_project (h : J ⊆ S) (he : ∀ i ∈ J, x i = y i) :
    Z x J ≤ Z y S := by
  apply sum_le_sum
  intro l _
  apply Finset.sup_le
  intro P hp
  obtain ⟨Q,hQ,h₁,h₂⟩ := extend_cut h hp
  have hs := mem_powerset.mp (mem_filter.mp hp).1
  rw [same_row (S := P) (fun i hi => he i (hs hi)),
      same_col (S := J \ P) (fun i hi => he i (Finset.mem_sdiff.mp hi).1)]
  exact (Nat.add_le_add (nullity_mono _ h₁) (nullity_mono _ h₂)).trans
    (Finset.le_sup (f := fun T => nullity (row y l) T + nullity (col y l) (S \ T)) hQ)

end Ramsey.Triangular

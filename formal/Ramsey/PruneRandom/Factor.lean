module
public import Ramsey.PruneRandom.Neighborhood
public import Ramsey.Signed.Contract

/-! # The optional edges split into an internal factor and independent stars -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.PruneRandom
open Signed Prune
open Guards (mark mark_of mark_not mark_nonneg mark_mono mark_union avg_product)

variable {r n t : ℕ} {P F M : Finset (Edge r)}

def incident (F : Finset (Edge r)) (i : Fin r) := F.filter (Touch i)

def mass (ω : Bits r n) (F : Finset (Edge r)) (X : Side r n) : ℝ :=
  ∏ e ∈ F, (1 + rowSign ω e X)

theorem factor_bounds (ω : Bits r n) (e : Edge r) (X : Side r n) :
    0 ≤ 1 + rowSign ω e X ∧ 1 + rowSign ω e X ≤ 2 := by
  have h : |rowSign ω e X| ≤ 1 := (abs_spin _).le
  constructor
  · linarith [(abs_le.mp h).1]
  · linarith [(abs_le.mp h).2]

theorem mass_nonneg (ω : Bits r n) (F : Finset (Edge r)) (X : Side r n) :
    0 ≤ mass ω F X := by
  exact prod_nonneg fun e _ => (factor_bounds ω e X).1

theorem mass_le (ω : Bits r n) (F : Finset (Edge r)) (X : Side r n) :
    mass ω F X ≤ 2^F.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun e _ => (factor_bounds ω e X).1)
    (fun e _ => (factor_bounds ω e X).2)

theorem inside_size (h : Legal t P F M) :
    (inside (center M) F).card ≤ 4*t*M.card := by
  have hs : inside (center M) F ⊆ center M ×ˢ center M :=
    fun _ he => mem_product.mpr (mem_filter.mp he).2
  apply (card_le_card hs).trans
  rw [card_product]
  calc
    _ ≤ (2*t)*(2*M.card) := Nat.mul_le_mul
      ((center_card M).trans (Nat.mul_le_mul_left _ h.size)) (center_card M)
    _ = _ := by ring

/-- Counting both possible orientations avoids any dependence on an ordering
of the positions in the incident-edge estimate. -/
theorem incident_size (h : Legal t P F M) (i : Fin r) (hi : i ∉ center M) :
    (incident F i).card ≤ 4*t := by
  have hs : incident F i ⊆ ({i} ×ˢ center M) ∪ (center M ×ˢ {i}) := by
    intro e he
    obtain ⟨hf,ht⟩ := mem_filter.mp he
    have hc := h.cover e hf
    rcases ht with hl | hr
    · have hn : e.1 ∉ center M := hl ▸ hi
      exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr hl.symm,hc.resolve_left hn⟩)
    · have hn : e.2 ∉ center M := hr ▸ hi
      exact mem_union_right _ (mem_product.mpr ⟨hc.resolve_right hn,mem_singleton.mpr hr.symm⟩)
  refine ((card_le_card hs).trans (card_union_le _ _)).trans ?_
  simp only [card_product,card_singleton,one_mul,mul_one]
  have := center_card M
  have := h.size
  omega

theorem one_factor (ω : Bits r n) (X Y : Side r n) (C : Finset (Fin r))
    (e : Edge r) (he : e.1 ∈ C ∨ e.2 ∈ C) :
    1 + rowSign ω e (patch C X Y) =
      (if e.1 ∈ C ∧ e.2 ∈ C then 1 + rowSign ω e X else 1) *
      ∏ i, if i ∉ C ∧ Touch i e then 1 + rowSign ω e (update X i (Y i)) else 1 := by
  rcases e with ⟨i,j⟩
  simp only at he ⊢
  by_cases hi : i ∈ C
  · by_cases hj : j ∈ C
    · have hh (k : Fin r) : ¬(k ∉ C ∧ Touch k (i,j)) := by
        simp only [Touch]; grind
      simp [hh,hi,hj,rowSign,valPair,patch]
    · have hn : i ≠ j := fun eq => hj (eq ▸ hi)
      rw [prod_eq_single j]
      · simp [Touch,hi,hj,rowSign,valPair,patch,update_of_ne hn]
      · intro k _ hk
        rw [ite_eq_right]
        simp only [Touch]; grind
      · simp
  · have hj := he.resolve_left hi
    have hn : j ≠ i := fun eq => hi (eq ▸ hj)
    rw [prod_eq_single i]
    · simp [Touch,hi,hj,rowSign,valPair,patch,update_of_ne hn]
    · intro k _ hk
      rw [ite_eq_right]
      simp only [Touch]; grind
    · simp

def outer (ω : Bits r n) (F M : Finset (Edge r)) (X : Side r n)
    (i : Fin r) (x : Fin n) :=
  if i ∈ center M then (1:ℝ) else mass ω (incident F i) (update X i x)

theorem factor (h : Legal t P F M) (ω : Bits r n) (X Y : Side r n) :
    mass ω F (patch (center M) X Y) =
      mass ω (inside (center M) F) X * ∏ i, outer ω F M X i (Y i) := by
  have hi (i : Fin r) :
      outer ω F M X i (Y i) =
        ∏ e ∈ F, if i ∉ center M ∧ Touch i e then
            1 + rowSign ω e (update X i (Y i)) else 1 := by
    by_cases hc : i ∈ center M <;> simp [outer,hc,mass,incident,prod_filter]
  simp_rw [hi]
  unfold mass
  rw [Finset.prod_comm (s := (univ : Finset (Fin r))) (t := F),inside,
    prod_filter,← prod_mul_distrib]
  exact prod_congr rfl fun e he => one_factor ω X Y (center M) e (h.cover e he)

end Ramsey.PruneRandom

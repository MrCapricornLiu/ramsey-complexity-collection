module
public import Ramsey.CellDag.Lens
public import Ramsey.CellRank.Result

/-! # Global interpolation covers from the punctured rank bound -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CellLens
open Parity CellTree CellDag CellRank

variable {m d t L : ℕ}

theorem cube_density (h : t * 2^m ≤ L * volume m d) :
    Density d t L (univ : Finset (Vert m)) := by
  intro T _
  have hc : T.card ≤ 2^m := by simpa [Vert] using card_le_univ T
  have hr := rank_bound m d m T hc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^m by positivity)
  calc
    t * T.card * 2^m = (t * 2^m) * T.card := by ring
    _ ≤ L * volume m d * T.card := Nat.mul_le_mul_right _ h
    _ = L * (volume m d * T.card) := by ring
    _ ≤ L * (2^m * rk d T) := Nat.mul_le_mul_left _ hr
    _ = L * rk d T * 2^m := by ring

theorem cube_cover (h : t * 2^m ≤ L * volume m d) :
    ∃ J : Fin L → Finset (Vert m), (∀ i, Interp d (J i)) ∧
      ∀ x, (univ.filter fun i => x ∈ J i).card = t := by
  obtain ⟨J,hJ,hc⟩ := exact_cover (cube_density h)
  exact ⟨J,fun i => (hJ i).2,fun x => hc x (mem_univ _)⟩

theorem two_pieces (h : Volumes m) :
    ∃ J : Bool → Finset (Vert m),
      (∀ i, Interp (degree m - 1) (J i)) ∧ ∀ x, ∃ i, x ∈ J i := by
  have h₁ := h.unary
  have h₂ : 1 * 2^m ≤ 2 * volume m (degree m - 1) := by omega
  obtain ⟨J,hJ,hc⟩ := cube_cover h₂
  refine ⟨J ∘ finTwoEquiv.symm,fun i => hJ _,?_⟩
  intro x
  have hp : 0 < (univ.filter fun i => x ∈ J i).card := by rw [hc]; decide
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact ⟨finTwoEquiv i,by simpa using (mem_filter.mp hi).2⟩

end Ramsey.CellLens

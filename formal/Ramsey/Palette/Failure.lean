module
public import Ramsey.Palette.Necessity
public import Ramsey.Palette.Sharp
public import Ramsey.Palette.Characterization

@[expose] public section

/-! # The largest low-index set cannot be dropped at any level -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

/-- With exactly 2q colours, every detection test with fewer than q
distinguished low positions passes through level q+1. Yet the descent
inclusion at level q+1 fails, even if there are further positions. -/
theorem Rich.failure [Fintype ι] [Fintype X] [Nonempty X] {q : ℕ}
    (h : Rich σ U) (hu : (1 : X → F) ∈ U) (hk : q < Fintype.card ι) (hr : R.card = 2*q) :
    (∀ (S : Finset ι), S.card ≤ q+1 → ∀ i ∈ S, ∀ J ⊆ S.erase i, J.card < q →
      Detects U (board σ R) S i J) ∧
    ¬idealSpace (ι := ι) U (board σ R) (q+1) ⊓ widthSpace U q ≤
      idealSpace U (board σ R) q := by
  refine ⟨fun S hs _ hi J hj hj' => h.detects hi hj (by omega), ?_⟩
  intro hdesc
  obtain ⟨S, -, hs⟩ := Finset.exists_subset_card_eq
    (show q+1 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hc := Finset.card_erase_of_mem hi
  exact h.sharp (R := R) hu hi (Finset.Subset.refl _) (by omega) (full_of_descent hu hs hi hdesc)

end Ramsey.Palette

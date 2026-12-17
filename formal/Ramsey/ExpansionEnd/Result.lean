module
public import Ramsey.ExpansionEnd.Scale

/-! # Uniform lower bounds for the original dynamic polynomial calculus -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.ExpansionEnd
open Palette Palette.Maximum Expansion BinaryRamsey

/-- Explicit version for one graph with expansion up to the palette size
divided by C. The same board works at every budget above the threshold. -/
theorem at_size {m C : ℕ} (board : BoardGoal) (hc : 1 ≤ C) (hm : 8 ≤ m)
    (hr : 512 ≤ 2^partBits m/C)
    (hg : ∃ E : Positions m → Fin 16 → Vert (partBits m),
      ExpansionGraph.Expand E (2^partBits m/C)) :
    ∀ L : ℕ, L < 2*(2^partBits m)^2 →
      ∃ p : Names m, Involutive p ∧ p.support.card ≤ L ∧
        ∀ g : RG m, simple g = instanceGraph p →
        ∀ (F : Type) [Field F] (D : ℕ), PC (cliqueInputs (Positions m) F g) D 1 →
          factor C * target m L ≤ (D:ℝ) := by
  obtain ⟨hlo,hhi⟩ := part_scale hm
  intro L hL
  by_cases hs : L < 2^(partBits m+15)
  · refine ⟨1,fun _ => rfl,by simp,?_⟩
    intro g _ F _ D hp
    exact scale_small hc hs (baseline hp)
  obtain ⟨a,ha,hw,hb,hl⟩ := choose_width hlo (le_of_not_gt hs) hL
  obtain ⟨E,he⟩ := hg
  obtain ⟨p,hp,hsup,hcost⟩ := realize board E he (by omega) ha (by omega) hw hb
  refine ⟨p,hp,hsup,?_⟩
  intro g h F _ D hpc
  exact scale_large hc hhi hr hl (hcost g h F D hpc)

/-- Uniform in the graph representation and in the coefficient field.
The expansion constant C gives the lower-bound constant 1/(2^20 C). -/
theorem finish : Ramsey.ExpansionGraph.Goal → Ramsey.Expansion.BoardGoal →
    Ramsey.Expansion.Goal := by
  rintro ⟨C,hC,hexp⟩ board
  obtain ⟨c₀,hg⟩ := eventually_atTop.1 hexp
  refine ⟨factor C,factor_pos hC,?_⟩
  filter_upwards [eventually_ge_atTop (16*(c₀+512*C+1))] with m hm
  have hm₈ : 8 ≤ m := by omega
  have hhi := (part_scale hm₈).2
  have hmin : c₀ ≤ 2^partBits m := by omega
  have hr : 512 ≤ 2^partBits m/C := (Nat.le_div_iff_mul_le hC).mpr (by omega)
  apply at_size board hC hm₈ hr
  apply hg _ hmin
  · simp [Vert]
  simp [Positions]
  omega

end Ramsey.ExpansionEnd

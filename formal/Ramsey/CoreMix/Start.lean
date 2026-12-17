module
public import Ramsey.CoreMix.FrameGoal
public import Ramsey.CoreCost.Plan
public import Ramsey.CoreFlow.Safe

/-! # From a prepared table and one seed to the assumptions on the sampler -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Placement Index Token Tuple Forbidden)
variable {k q L M : ℕ} {V G : Type} [Fintype G] {f : Front}
  {R : Forbidden k V} {e : Fin k → Fin q → V} {A W B : Table (Fin k) (Fin q)}
  {g : Fin k → G} {E : G → G → Prop} {D : Fin k → Fin k → ℝ}
  {T Y : Fin k → Finset (Fin q)} {K : Fin k → Finset (Index k)}
  {active : Fin k → Fin q → Prop} {code : Fin k → Fin q → Token k L}
  {Z : Finset (Token k L)} {U : Token k L → Fin k → Finset (Fin q)} {c : ℝ}
  {z : Token k L} {π : Fin k → ℕ}

theorem Front.Valid.keep (h : f.Valid k) :
    0 < 1 - f.χ ∧ 1 - f.χ ≤ 1 := by
  obtain ⟨_,_,h₁,h₂,_⟩ := h.room
  constructor <;> linarith

theorem Front.Valid.size (h : f.Valid k) : 0 ≤ f.H₀ ∧ f.H₀ ≤ f.b.short.atom ∧
    f.H₀ / (1-f.χ) = f.b.H := by
  have d := h.budget
  have ha := one_le_pow₀ (factor_ge d.exp.2.1.le) (n:=k)
  have hb := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) d.active.1
  have hh := d.active.2
  have hl := h.keep
  have ht := le_mul_of_one_le_right hh ha
  unfold Front.H₀
  refine ⟨mul_nonneg hl.1.le hh,?_,mul_div_cancel_left₀ _ hl.1.ne'⟩
  exact (mul_le_of_le_one_left hh hl.2).trans (ht.trans ((le_mul_of_one_le_right
    (hh.trans ht) hb).trans d.start))

theorem Front.Valid.localSize (h : f.Valid k) (x : ℝ)
    (hx : 0 < x) (hi : f.floor ≤ (1-f.χ) * x) : 1/x ≤ f.H₀ := by
  rw [div_le_iff₀ hx,Front.H₀]
  have ha := mul_le_mul_of_nonneg_right hi h.budget.active.2
  linarith only [ha,h.floor]

theorem ready [Nonempty (Fin k)]
    (trimStart : PreparedTrimGoal) (h : f.Valid k) (ht : Template A)
    (hh : Annotated f.b R e (reserved g E) A W B)
    (hd : Prepared f.b.ν M A c (flat T) g E D) (hb : ∀ S, mass (charge D) S ≤ f.b.z*S.card)
    (sl : Slices M e (retained g E) T K active code Z U)
    (hs : Large f T K L)
    (hv : mixedC4 (flat (U z)) (rest A D (reserved g E)) ≤ 2*(f.b.ν+12/(k:ℝ))) :
    ∃ Y π, Ready f.b W B (rest A D (reserved g E)) (restrict (flat (U z)) Y)
        (price D (reserved g E)) (plan D) (reserved g E) π ∧
      ∀ i v, restrict (flat (U z)) Y i v ≤ flat (U z) i v / (1-f.χ) := by
  have hp (S : Finset (Fin k)) : 2 * mass (plan D) S ≤ f.b.z*S.card := by
    rw [← mass_charge]
    exact hb S
  obtain ⟨π,hπ,hgood⟩ := CoreCost.forward _ (plan D) f.b.z univ
    (fun i => by simp [plan,defer,hd.model.diag]) (fun S _ => hp S)
  have h₁ (i : Fin k) : load (plan D) (before π univ i) i ≤ f.b.z := by
    simpa only [before,preceding,empty_union] using hgood i (mem_univ _)
  have h₂ (i : Fin k) : 0 < (U z i).card := by rw [sl.size]; exact sl.positive _
  have h₃ (i : Fin k) : 1 / ((U z i).card:ℝ) ≤ f.H₀ := by
    rw [sl.size]
    exact h.localSize _ (by exact_mod_cast sl.positive i) (hs.localSize i)
  have h₄ := trimStart hd ht hh.weights hh.rule h.size.1 h.size.2.1 h.budget.cuts.1
    h.budget.cuts.2 hh.short h₂ h₃
    (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; exact h.high)
    hπ h.z h₁ (s:=f.steps) (χ:=f.χ) (Δ:=f.Δ) (ξ:=f.ξ) (by rw [Fintype.card_fin]; exact h.room)
  obtain ⟨hm,Y,π',hy⟩ := h₄
  rw [Fintype.card_fin] at hy
  refine ⟨Y,π',⟨by rw [Fintype.card_fin]; exact h.budget,h.list,hh.weights,hm,
    hh.short,hh.long,?_,hy.inj,?_,hy.cycles.trans h.error,?_,hd.pay,hd.reserve⟩,hy.dominates⟩
  · rw [← h.size.2.2]; exact hy.atoms
  · exact fun _ _ v => (hy.start _ _ v).trans h.loss
  exact hp

end Ramsey.CoreMix

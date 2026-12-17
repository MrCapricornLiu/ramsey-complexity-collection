module
public import Ramsey.CellDag.Words
public import Ramsey.Near.Dual

/-! # Point interpolation on a region hit by no dual word -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Parity

variable {σ τ : Type} {d r : ℕ}

def substitute (u : Point σ → Point τ) : Func τ →ₗ[K] Func σ where
  toFun f := f ∘ u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate argument of BranchSemantic, with arbitrary affine inputs. -/
theorem substitute_V (u : Point σ → Point τ)
    (hu : ∀ z, coord z ∘ u ∈ V σ 1) {f : Func τ} (hf : f ∈ V τ d) :
    f ∘ u ∈ V σ d := by
  suffices V τ d ≤ (V σ d).comap (substitute u) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  apply V_mono σ hs
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    have he : substitute u (bitMon K (∅ : Finset τ)) = 1 := by
      funext a; simp [substitute,bitMon]
    rw [he]
    exact one_V _ _
  | @insert z s hz ih =>
    have he : substitute u (bitMon K (insert z s)) =
        substitute u (bitMon K s) * (coord z ∘ u) := by
      funext a; simp [substitute,bitMon,prod_insert hz,coord,mul_comm]
    rw [he,card_insert_of_notMem hz]
    exact mul_V ih (hu z)

theorem interpolate_pinned [Fintype σ] (B : Point σ → Prop)
    (hit : ∀ f ∈ V σ r, f ≠ 0 → ∃ x, f x ≠ 0 ∧ ¬B x)
    (hdeg : Fintype.card σ ≤ d + r + 1) (z : Point σ) :
    ∃ f ∈ V σ d, ∀ x, B x → f x = if x = z then 1 else 0 := by
  suffices Pi.single z (1 : K) ∈ V σ d ⊔ vanish K B by
    obtain ⟨f,hf,g,hg,h⟩ := Submodule.mem_sup.mp this
    refine ⟨f,hf,fun x hx => ?_⟩
    have he := congrFun h x
    simp only [Pi.add_apply,hg x hx,add_zero,Pi.single_apply] at he
    exact he
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have ha := (Submodule.mem_dualAnnihilator φ).mp hφ
  let w := fun x => φ (Pi.single x 1)
  have hw : w ∈ V σ r := by
    apply Near.dual _ hdeg
    intro f hf
    have he : f = ∑ x, f x • (Pi.single x 1 : Func σ) := by
      funext x; simp [Finset.sum_apply,Pi.single_apply]
    have h := ha f (Submodule.mem_sup_left hf)
    rw [he,map_sum] at h
    refine Eq.trans ?_ h
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
  by_contra h
  obtain ⟨x,hx,hxB⟩ := hit w hw (fun hw => h (congrFun hw z))
  apply hx
  apply ha
  apply Submodule.mem_sup_right
  intro y hy
  exact Pi.single_eq_of_ne (show y ≠ x by rintro rfl; contradiction) _

end Ramsey.CellDag

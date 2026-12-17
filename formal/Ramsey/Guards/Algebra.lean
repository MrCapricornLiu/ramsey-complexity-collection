module
public import Ramsey.Guards.Goal

/-! # Ordered pairs of binary vectors and triangular independence -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical
namespace Ramsey.Guards

abbrev K := ZMod 2
abbrev Plane (h : ℕ) := Submodule K (Addr h)
abbrev Cell (h q : ℕ) :=
  {a : Addr h × Addr h × Addr q // dotProduct a.1 a.2.1 = 1}

variable {h q : ℕ}

def Cell.u (p : Cell h q) : Addr h := p.val.1
def Cell.w (p : Cell h q) : Addr h := p.val.2.1
def Cell.z (p : Cell h q) : Addr q := p.val.2.2

theorem Cell.diag (p : Cell h q) : dotProduct p.u p.w = 1 := p.property

theorem bit_one {x : K} (hx : x ≠ 0) : x = 1 :=
  (show ∀ a : K, a ≠ 0 → a = 1 by decide) x hx

def pairing (h : ℕ) : LinearMap.BilinForm K (Addr h) :=
  LinearMap.mk₂ K dotProduct add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul

theorem pairing_nondegenerate (h : ℕ) : (pairing h).Nondegenerate := by
  exact ⟨fun _ h₀ => dotProduct_eq_zero_iff.mp h₀,
    fun x h₀ => dotProduct_eq_zero_iff.mp fun y => (dotProduct_comm x y).trans (h₀ y)⟩

theorem pairing_refl (h : ℕ) : (pairing h).IsRefl := by
  intro x y h₀
  exact (dotProduct_comm y x).trans h₀

def perp (U : Plane h) : Plane h := (pairing h).orthogonal U

theorem mem_perp {x : Addr h} {U : Plane h} :
    x ∈ perp U ↔ ∀ y ∈ U, dotProduct y x = 0 := Iff.rfl

theorem perp_perp (U : Plane h) : perp (perp U) = U :=
  LinearMap.BilinForm.orthogonal_orthogonal (pairing_nondegenerate h) (pairing_refl h) U

theorem dim_perp (U : Plane h) : finrank K (perp U) = h - finrank K U := by
  unfold perp
  rw [LinearMap.BilinForm.finrank_orthogonal (pairing_nondegenerate h)]
  simp [Addr, K]

theorem dim_le (U : Plane h) : finrank K U ≤ h := by
  simpa [Addr,K] using U.finrank_le

theorem plane_card (U : Plane h) : Fintype.card U = 2 ^ finrank K U := by
  rw [Module.card_eq_pow_finrank (K := K)]
  simp [K,ZMod.card]

section
variable {h : ℕ} {I : Type} [LinearOrder I] [Fintype I]

theorem independent_of_past (v : I → Addr h)
    (hp : ∀ i, v i ∉ span K (v '' Set.Iio i)) : LinearIndependent K v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  by_contra hj
  let S := univ.filter fun i => a i ≠ 0
  have hs : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let m := S.max' hs
  have hm : a m ≠ 0 := (mem_filter.mp (S.max'_mem hs)).2
  let U := span K (v '' Set.Iio m)
  have hm' : ∑ i ∈ univ.erase m, a i • v i ∈ U := by
    apply Submodule.sum_mem
    intro i hi
    by_cases hz : a i = 0
    · simp [hz]
    apply U.smul_mem
    apply subset_span
    have his : i ∈ S := mem_filter.mpr ⟨mem_univ _, hz⟩
    exact ⟨i, lt_of_le_of_ne (le_max' S i his) (mem_erase.mp hi).1, rfl⟩
  rw [← add_sum_erase _ _ (mem_univ m), bit_one hm, one_smul] at ha
  apply hp m
  rw [eq_neg_of_add_eq_zero_left ha]
  exact U.neg_mem hm'

theorem triangular (u w : I → Addr h)
    (hd : ∀ i, dotProduct (u i) (w i) = 1)
    (he : ∀ i j, i < j → dotProduct (u i) (w j) = 0) :
    LinearIndependent K u := by
  apply independent_of_past
  intro i hi
  have hz : dotProduct (u i) (w i) = 0 := by
    refine Submodule.span_induction
      (p := fun x _ => dotProduct x (w i) = 0) ?_ ?_ ?_ ?_ hi
    · rintro _ ⟨j,hj,rfl⟩
      exact he j i hj
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro a x _ hx
      rw [smul_dotProduct, hx, smul_zero]
  exact zero_ne_one (hz.symm.trans (hd i))

theorem triangular_right (u w : I → Addr h)
    (hd : ∀ i, dotProduct (u i) (w i) = 1)
    (he : ∀ i j, i < j → dotProduct (u i) (w j) = 0) :
    LinearIndependent K w := by
  exact triangular (I := Iᵒᵈ) w u (fun i => (dotProduct_comm _ _).trans (hd i))
    (fun i j hij => (dotProduct_comm _ _).trans (he j i hij))

end

end Ramsey.Guards

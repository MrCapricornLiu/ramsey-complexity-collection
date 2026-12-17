module
public import Ramsey.Slice.Sampling

/-! # Homogeneous sets in binary symplectic graphs -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset Submodule Module
namespace Ramsey.Slice
open Parity (K)

abbrev Vec (D : Type) := (D → K) × (D → K)

variable {D I : Type} [Fintype D]

def form (D : Type) [Fintype D] : LinearMap.BilinForm K (Vec D) :=
  LinearMap.mk₂ K (fun x y => ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i))
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring)
    (fun a x y => by simp [mul_sum,mul_add,mul_assoc])
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring)
    (fun a x y => by simp [mul_sum,mul_add,mul_left_comm])

theorem form_def (x y : Vec D) :
    form D x y = ∑ i, (x.1 i*y.2 i + x.2 i*y.1 i) := rfl

theorem flip (x y : Vec D) : form D x y = form D y x := by
  rw [form_def,form_def]
  exact sum_congr rfl fun _ _ => by ring

theorem alt (x : Vec D) : form D x x = 0 :=
  sum_eq_zero (f:=fun i => x.1 i*x.2 i + x.2 i*x.1 i) fun i _ =>
    (show ∀ a b : K, a*b + b*a = 0 by decide) _ _

theorem nondegenerate (D : Type) [Fintype D] : (form D).Nondegenerate := by
  have h (x : Vec D) (hx : ∀ y, form D x y = 0) : x = 0 := by
    apply Prod.ext
    · funext i
      simpa [form_def,Pi.single_apply] using hx (0,Pi.single i 1)
    · funext i
      simpa [form_def,Pi.single_apply] using hx (Pi.single i 1,0)
  exact ⟨h,fun y hy => h y (fun x => (flip y x).trans (hy x))⟩

theorem isotropic (v : I → Vec D) (h : ∀ i j, i ≠ j → form D (v i) (v j) = 0) :
    finrank K (span K (Set.range v)) ≤ Fintype.card D := by
  let W := span K (Set.range v)
  have hle : W ≤ (form D).orthogonal W := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    intro y hy
    refine Submodule.span_induction (p:=fun y _ => form D y (v i) = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      by_cases e : j = i
      · rw [e,alt]
      exact h j i e
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by simp [h₁,h₂]
    · exact fun _ _ _ h₁ => by simp [h₁]
  have he := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal (nondegenerate D),finrank_prod,
    finrank_pi] at he
  change finrank K W ≤ _
  omega

/-- Adding a constant coordinate changes the off-diagonal ones
to zeros and leaves a one on the diagonal. -/
theorem clique [Fintype I] (v : I → Vec D)
    (h : ∀ i j, i ≠ j → form D (v i) (v j) = 1) :
    Fintype.card I ≤ 2*Fintype.card D + 1 := by
  let w (i) : Vec D × K := (v i,1)
  have hlin : LinearIndependent K w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    let φ : Vec D × K →ₗ[K] K :=
      ((form D (v i)).comp (LinearMap.fst _ _ _)) + LinearMap.snd _ _ _
    have hp (j) : φ (w j) = if j = i then 1 else 0 := by
      change form D (v i) (v j) + 1 = _
      by_cases e : j = i
      · simp [e,alt]
      rw [h _ _ (Ne.symm e),ite_eq_right e]
      decide
    have he := congrArg φ ha
    simpa [map_sum,hp] using he
  have he := hlin.fintype_card_le_finrank
  rw [finrank_prod,finrank_self,finrank_prod,finrank_pi,← two_mul] at he
  exact he

end Ramsey.Slice

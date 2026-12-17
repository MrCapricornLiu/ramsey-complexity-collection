module
public import Ramsey.Exposure.Symmetry

/-! # Explicit transvections fixing the old labels -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {h : ℕ}

def shear (z d : Addr h) : Addr h →ₗ[K] Addr h where
  toFun x := x + dotProduct x z • d
  map_add' x y := by rw [add_dotProduct,add_smul]; abel
  map_smul' c x := by simp [smul_add,smul_dotProduct,smul_smul]

theorem shear_invol (z d : Addr h) (hz : dotProduct z d = 0) : Involutive (shear z d) := by
  intro x
  change x + dotProduct x z • d + dotProduct (x + dotProduct x z • d) z • d = x
  rw [add_dotProduct,smul_dotProduct,dotProduct_comm d z,hz,smul_zero,add_zero,
    add_assoc,← add_smul,show ∀ a : K, a+a = 0 by decide,zero_smul,add_zero]

def tunnel (z d : Addr h) (hz : dotProduct z d = 0) : Twin h where
  u := LinearEquiv.ofInvolutive _ (shear_invol z d hz)
  w := LinearEquiv.ofInvolutive _ (shear_invol d z ((dotProduct_comm _ _).trans hz))
  pair x y := by
    change dotProduct (x + dotProduct x z • d) (y + dotProduct y d • z) = dotProduct x y
    rw [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,add_dotProduct,
      smul_dotProduct,dotProduct_comm d z,hz,smul_zero,add_zero,dotProduct_comm d y,
      smul_eq_mul,smul_eq_mul,mul_comm (dotProduct y d),add_assoc,
      show ∀ a : K, a+a = 0 by decide,add_zero]

theorem separate (U : Plane h) (x : Addr h) (hx : x ∉ U) :
    ∃ z ∈ perp U, dotProduct x z = 1 := by
  have hn : x ∉ perp (perp U) := by rwa [perp_perp]
  rw [mem_perp] at hn
  push Not at hn
  obtain ⟨z,hz,he⟩ := hn
  exact ⟨z,hz,(dotProduct_comm _ _).trans (bit_one he)⟩

theorem rank_plus_two (V : Plane h) (z y : Addr h) :
    finrank K (V ⊔ span K {z,y} : Plane h) ≤ finrank K V + 2 := by
  have h₂ : finrank K (span K {z,y}) ≤ 2 := by
    have hr := finrank_span_finset_le_card (R:=K) ({z,y} : Finset (Addr h))
    have hcard : ({z,y} : Finset (Addr h)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    apply le_trans _ hcard
    rw [← show (({z,y} : Finset (Addr h)) : Set (Addr h)) = {z,y} by simp]
    exact hr
  have := finrank_sup_add_finrank_inf_eq V (span K {z,y})
  omega

/-- Keep all old rows in U, all old columns in V, and the new column y
fixed. There are many choices for the new row unless it lies in U. -/
theorem directions (U V : Plane h) (x y : Addr h) :
    ∃ (A : Plane h) (f : A → Twin h),
      h ≤ finrank K A + (finrank K V + 2) + h * stall U x ∧
      ∀ a, (f a).fixes U V ∧ (f a).u x = x + a.val ∧ (f a).w y = y := by
  by_cases hx : x ∈ U
  · refine ⟨⊥,fun _ => Twin.ident _,by simp [stall,hx],?_⟩
    intro a
    have he : a.val = 0 := a.property
    rw [he,add_zero]
    exact ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl,rfl⟩
  obtain ⟨z,hz,he⟩ := separate U x hx
  let H := (V ⊔ span K {z,y} : Plane h)
  let A := perp H
  have hz' : z ∈ H := (le_sup_right : span K {z,y} ≤ H)
    (subset_span (Set.mem_insert _ _))
  have hy' : y ∈ H := (le_sup_right : span K {z,y} ≤ H)
    (subset_span (by simp))
  have hd (a : A) (v : Addr h) (hv : v ∈ H) : dotProduct v a.val = 0 :=
    (mem_perp.mp a.property) v hv
  refine ⟨A,fun a => tunnel z a.val (hd a z hz'),?_,?_⟩
  · have hm : finrank K H ≤ finrank K V + 2 := rank_plus_two _ _ _
    have ha : finrank K A = h - finrank K H := dim_perp H
    omega
  intro a
  have hw (v) (hv : v ∈ H) : shear a.val z v = v := by
    change v + dotProduct v a.val • z = v
    rw [hd a v hv,zero_smul,add_zero]
  refine ⟨⟨?_,fun v hv => hw v ((le_sup_left : V ≤ H) hv)⟩,?_,hw y hy'⟩
  · intro v hv
    change v + dotProduct v z • a.val = v
    rw [(mem_perp.mp hz) _ hv,zero_smul,add_zero]
  change x + dotProduct x z • a.val = x + a.val
  rw [he,one_smul]

end Ramsey.Exposure

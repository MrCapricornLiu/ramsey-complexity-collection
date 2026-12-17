module
public import Ramsey.Exposure.Projection
public import Ramsey.Exposure.Nullity

/-! # Invariance of tuple weights under opposite changes of basis -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {I : Type} {h t r n : ℕ}

structure Twin (h : ℕ) where
  u : Addr h ≃ₗ[K] Addr h
  w : Addr h ≃ₗ[K] Addr h
  pair : ∀ x y, dotProduct (u x) (w y) = dotProduct x y

namespace Twin

def ident (h : ℕ) : Twin h :=
  ⟨LinearEquiv.refl _ _,LinearEquiv.refl _ _,fun _ _ => rfl⟩

def transpose (a : Twin h) : Twin h where
  u := a.w
  w := a.u
  pair x y := (dotProduct_comm _ _).trans ((a.pair y x).trans (dotProduct_comm _ _))

def move (a : Twin h) : Cell h 0 ≃ Cell h 0 where
  toFun p := ⟨(a.u p.u,a.w p.w,p.z),(a.pair p.u p.w).trans p.diag⟩
  invFun p := ⟨(a.u.symm p.u,a.w.symm p.w,p.z),by
    rw [← a.pair,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact p.diag⟩
  left_inv p := by apply Subtype.ext; simp [Cell.u,Cell.w,Cell.z]
  right_inv p := by apply Subtype.ext; simp [Cell.u,Cell.w,Cell.z]

theorem move_u (a : Twin h) (p : Cell h 0) : (a.move p).u = a.u p.u := rfl
theorem move_w (a : Twin h) (p : Cell h 0) : (a.move p).w = a.w p.w := rfl
theorem move_ident (p : Cell h 0) : (ident h).move p = p := rfl

def fixes (a : Twin h) (U V : Plane h) : Prop :=
  (∀ x ∈ U, a.u x = x) ∧ ∀ y ∈ V, a.w y = y

theorem fix_cell (a : Twin h) {U V : Plane h} (ha : a.fixes U V)
    (p : Cell h 0) (hu : p.u ∈ U) (hw : p.w ∈ V) : a.move p = p := by
  apply Subtype.ext
  change (a.u p.u,a.w p.w,p.z) = _
  rw [ha.1 _ hu,ha.2 _ hw]
  rfl

def action (a : Fin r → Twin (t-1)) : Lab t r ≃ Lab t r :=
  Equiv.piCongrRight fun l => (a l).move

theorem preserves_nu (u : Addr h ≃ₗ[K] Addr h) (v : I → Addr h) (A : Finset I) :
    nullity (u ∘ v) A = nullity v A := by
  have e := (u.submoduleMap (plane v A)).finrank_eq
  unfold plane at e
  rw [map_span,LinearEquiv.coe_toLinearMap,Set.image_image] at e
  unfold nullity
  rw [e]
  rfl

theorem weight_invariant [LinearOrder I] (a : Fin r → Twin (t-1)) (x : Labels I t r)
    (S : Finset I) : weight S (action a ∘ x) = weight S x := by
  have hr (l : Fin r) (A : Finset I) :
      nullity (row (action a ∘ x) l) A = nullity (row x l) A :=
    preserves_nu (a l).u _ _
  have hc (l : Fin r) (A : Finset I) :
      nullity (col (action a ∘ x) l) A = nullity (col x l) A :=
    preserves_nu (a l).w _ _
  have hf : free (action a ∘ x) S ↔ free x S := by
    have hd (l : Fin r) (i j : I) :
        dotProduct (row (action a ∘ x) l i) (col (action a ∘ x) l j) =
          dotProduct (row x l i) (col x l j) := (a l).pair _ _
    unfold free
    simp_rw [hd]
  unfold weight
  simp_rw [hf,regular,Z,cut,hr,hc]

theorem part_invariant (a : Fin r → Twin (t-1)) {J : Site n}
    (σ : J ↪ Fin t) (x : Labels (Fin n) t r) :
    part σ (action a ∘ x) = part σ x := by
  symm
  apply Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl (Fin t)) (action a))
  intro y
  change weight univ (fill σ x y) = weight univ (fill σ (action a ∘ x) (action a ∘ y))
  rw [fill_map,weight_invariant]

theorem L_invariant (a : Fin r → Twin (t-1)) (J : Site n) (x : Labels (Fin n) t r) :
    L J (action a ∘ x) = L J x :=
  sum_congr rfl fun σ _ => part_invariant a σ x

end Twin

end Ramsey.Exposure

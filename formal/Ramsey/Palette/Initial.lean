module
public import Ramsey.Palette.Affine

@[expose] public section

/-! # Leaf certificates and affine size on the restricted cube -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {σ : Vert a → Vert d}

open Parity

private def agrees (z : Free m a) (v : Bool) : Func (Free m a) :=
  fun w => if w z = v then 1 else 0

private theorem append {L : Set (Point (Free m a))} {P : Func (Free m a)} {t : ℕ}
    (hP : Approx (forms L) t P) (i : Positions m) (x : Vert a)
    (h : ∀ w ∈ L, (fun j => w (i,j)) = x) (S : Finset (Fin a)) :
    Approx (forms L) (t + S.card) (P * ∏ j ∈ S, agrees (i,j) (x j)) := by
  induction S using Finset.induction_on with
  | empty => simpa using hP
  | @insert j S hj ih =>
    have h₀ : agrees (i,j) (x j) ∈ V _ 1 := by
      cases hx : x j
      · have he : agrees (i,j) false = 1 - coord (i,j) := by
          funext w
          cases hw : w (i,j) <;> simp [agrees, coord, hw]
        exact he.symm ▸ Submodule.sub_mem _ (one_V _ 1) (coord_V (i,j))
      · have he : agrees (i,j) true = coord (i,j) := by
          funext w
          simp [agrees, coord]
        exact he.symm ▸ coord_V (i,j)
    have he : agrees (i,j) (x j) - 1 ∈ forms L := by
      refine ⟨Submodule.sub_mem _ h₀ (one_V _ _), ?_⟩
      intro w hw
      have hw' : w (i,j) = x j := congrFun (h w hw) j
      simp [agrees, hw']
    rw [Finset.card_insert_of_notMem hj, ← Nat.add_assoc, Finset.prod_insert hj,
      mul_comm (agrees _ _), ← mul_assoc]
    simpa using ih.more he

private theorem agrees_prod (w : Point (Free m a)) (i : Positions m) (x : Vert a) :
    (∏ j, agrees (i,j) (x j)) w = if (fun j => w (i,j)) = x then 1 else 0 := by
  simp [Finset.prod_apply, agrees, Fintype.prod_ite_zero, funext_iff]

theorem pair_admissible (hr : 3 ≤ r) :
    Admissible (PairLeaf (m := m) σ) (barrier m σ r) (2*a) := by
  rintro L ⟨i,j,hij,x,y,he,hL⟩
  have h₁ := append (Approx.one (A := forms L)) i x (fun w hw => (hL w hw).1) Finset.univ
  have h₂ := append h₁ j y (fun w hw => (hL w hw).2) Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin, one_mul, zero_add] at h₂
  refine ⟨a+a,by omega,_,?_,h₂⟩
  let p := forbid (F := K) i j x y
  have hp : p ∈ inputs (board σ Finset.univ) K := forbidden hij he
  have hm := ideal_mono _ _ (show 2 ≤ r-1 by omega) (eval_input (a/32) hp)
  have hq : asArray ((∏ v, agrees (i,v) (x v)) * (∏ v, agrees (j,v) (y v))) = peval p := by
    funext w
    simp only [asArray, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, agrees_prod, p,
      peval_forbid, uncurry]
    split_ifs <;> grind
  rwa [barrier, Submodule.mem_comap, hq]

theorem Section.affine (h : Section e σ g) (hσ : Rich σ (rm K (a/32)))
    (hr : 3 ≤ r) (hc : 2*r ≤ 2^d+1) {t : ℕ} {z : ℝ} (hw : 2*a ≤ t)
    (hd : 3*t+2 < r*(a/32+1)) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(3*(m:ℝ)*a) ≤ t) (π : Parity.Refutation (cliqueLeaf g) n) :
    Real.exp (z*t/2) ≤ 2*(n:ℝ) := by
  apply affine_size (h.restrictProof π) (stable hσ (by omega : 1 ≤ r) hc hd)
    (proper hσ hc) (pair_admissible hr) hw le_rfl hz hz'
  simpa [Free, Positions] using ht

end Ramsey.Palette

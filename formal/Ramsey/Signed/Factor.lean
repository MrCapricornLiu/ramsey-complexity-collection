module
public import Ramsey.Signed.Diagonal

/-! # Exterior nonnegative factors for a maximal matching -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
namespace CrossMatch

variable {r n d t κ : ℕ} {A B : Finset (Fin r)} {H : Finset (Edge r)}
    (m : CrossMatch A B H t) (ω : Bits r n) (T : Tables r n d) (E : Finset (Edge r))
    (u : Dual d) (X Y : Side r n)

def leftFactor (x : Side t n) : ℝ :=
  mark (SideOK ω false A (extend m.p x X)) *
    ∏ e ∈ used m.p ×ˢ m.restR, factorAt ω T E H u (extend m.p x X) Y e

def rightFactor (y : Side t n) : ℝ :=
  mark (SideOK ω true B (extend m.q y Y)) *
    ∏ e ∈ m.restL ×ˢ used m.q, factorAt ω T E H u X (extend m.q y Y) e

def between : CrossWeight t n :=
  fun i j => cell ω T E H u (m.p i,m.q j)

theorem leftFactor_bound (s : Scale r n κ) (x : Side t n) :
    |m.leftFactor ω T E u X Y x| ≤ (κ:ℝ)^t := by
  rw [leftFactor,abs_mul,abs_of_nonneg (mark_nonneg _)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (mark_one _))
  apply box_bound s _ _ _ _ (fun _ => cell_bound _ _ _ _ _ _ _ _)
  rw [used_card m.pinj,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (row_limit _)

theorem rightFactor_bound (s : Scale r n κ) (y : Side t n) :
    |m.rightFactor ω T E u X Y y| ≤ (κ:ℝ)^t := by
  rw [rightFactor,abs_mul,abs_of_nonneg (mark_nonneg _)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (mark_one _))
  apply box_bound s _ _ _ _ (fun _ => cell_bound _ _ _ _ _ _ _ _)
  rw [used_card m.qinj]
  exact Nat.mul_le_mul_right _ (row_limit _)

theorem diag_eq (x y : Side t n) :
    (∏ e ∈ used m.p ×ˢ used m.q,
      factorAt ω T E H u (extend m.p x X) (extend m.q y Y) e) =
      diagProduct (slice ω m.p m.q) (m.between ω T E u) x y := by
  rw [used_prod m.pinj m.qinj,diagProduct]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro i _
  rw [factorAt,diagFactor]
  simp only [m.pinj.extend_apply,m.qinj.extend_apply]
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl,cell,ite_eq_left (m.diag j)]
    rfl
  rw [ite_eq_right h]
  rfl

end CrossMatch

end

section
theorem mark_absorb {P Q : Prop} (h : Q → P) : mark Q = mark P * mark Q := by
  by_cases hq : Q
  · rw [mark_of (h hq),one_mul]
  rw [mark_not hq,mul_zero]

namespace CrossMatch

variable {r n d t : ℕ} {A B : Finset (Fin r)} {H : Finset (Edge r)}
    (m : CrossMatch A B H t) (ω : Bits r n) (T : Tables r n d) (E : Finset (Edge r))
    (u : Dual d) (X Y : Side r n) (x y : Side t n)

theorem ext_eq :
    (∏ e ∈ m.restL ×ˢ m.restR,
      factorAt ω T E H u (extend m.p x X) (extend m.q y Y) e) =
      ∏ e ∈ m.restL ×ˢ m.restR, factorAt ω T E ∅ u X Y e := by
  apply prod_congr rfl
  intro e he
  rw [factorAt,used_out (mem_product.mp he).1,used_out (mem_product.mp he).2,
    factorAt,cell,cell,ite_eq_right (m.untouched he),ite_eq_right (notMem_empty _)]

theorem left_eq :
    (∏ e ∈ used m.p ×ˢ m.restR,
      factorAt ω T E H u (extend m.p x X) (extend m.q y Y) e) =
      ∏ e ∈ used m.p ×ˢ m.restR, factorAt ω T E H u (extend m.p x X) Y e := by
  apply prod_congr rfl
  intro e he
  rw [factorAt,used_out (mem_product.mp he).2,factorAt]

theorem right_eq :
    (∏ e ∈ m.restL ×ˢ used m.q,
      factorAt ω T E H u (extend m.p x X) (extend m.q y Y) e) =
      ∏ e ∈ m.restL ×ˢ used m.q, factorAt ω T E H u X (extend m.q y Y) e := by
  apply prod_congr rfl
  intro e he
  rw [factorAt,used_out (mem_product.mp he).1,factorAt]

theorem split_integrand :
    integrand ω T A B E H u (extend m.p x X) (extend m.q y Y) =
      integrand ω T m.restL m.restR E ∅ u X Y *
        (m.leftFactor ω T E u X Y x * m.rightFactor ω T E u X Y y *
          diagProduct (slice ω m.p m.q) (m.between ω T E u) x y) := by
  have hL : SideOK ω false A (extend m.p x X) → SideOK ω false m.restL X := SideOK.sub
  have hR : SideOK ω true B (extend m.q y Y) → SideOK ω true m.restR Y := SideOK.sub
  rw [integrand,mark_absorb hL,mark_absorb hR,
    rectangle_split m.leftSub m.rightSub,
    show A \ used m.p = m.restL by rfl,show B \ used m.q = m.restR by rfl,
    m.ext_eq,m.left_eq,m.right_eq,m.diag_eq,
    integrand,leftFactor,rightFactor]
  ring

end CrossMatch

end

section
variable {r n d t κ : ℕ} {A B : Finset (Fin r)} {H : Finset (Edge r)}
    {ω : Bits r n} {T : Tables r n d}

theorem avg_pair_insert [NeZero n] {p q : Fin t → Fin r} (hp : Injective p) (hq : Injective q)
    (f : Side r n → Side r n → ℝ) :
    (𝔼 X, 𝔼 Y, f X Y) = 𝔼 X, 𝔼 Y, 𝔼 x, 𝔼 y, f (extend p x X) (extend q y Y) := by
  rw [avg_inserted hp]
  apply expect_congr rfl
  intro X _
  rw [expect_comm (univ : Finset (Side r n)) (univ : Finset (Side t n))]
  exact expect_congr rfl fun _ _ => avg_inserted hq _

namespace CrossMatch

variable (m : CrossMatch A B H t)

theorem inner_bound (ht : Tests (graph ω) d T) (good : GoodExact ω κ)
    (s : Scale r n κ) (htp : 1 ≤ t) (E : Finset (Edge r))
    (u : Dual d) (X Y : Side r n) :
    |𝔼 x, 𝔼 y, integrand ω T A B E H u (extend m.p x X) (extend m.q y Y)| ≤
      (tiny κ 29)^t * integrand ω T m.restL m.restR E ∅ u X Y := by
  simp only [m.split_integrand,← mul_expect]
  have hm := good.sim t htp m.fits m.p m.q m.pinj m.qinj
  have hn := ht.integrand_nonneg m.restL m.restR E u X Y
  rw [abs_mul,abs_of_nonneg hn,mul_comm ((tiny κ 29)^t)]
  exact mul_le_mul_of_nonneg_left (hm.unscale s good.unit m.fits
    (m.leftFactor ω T E u X Y) (m.rightFactor ω T E u X Y) (m.between ω T E u)
    (m.leftFactor_bound ω T E u X Y s) (m.rightFactor_bound ω T E u X Y s)
    (fun _ _ _ _ => cell_bound _ _ _ _ _ _ _ _)) hn

theorem Z_bound [NeZero n] (ht : Tests (graph ω) d T) (good : GoodExact ω κ)
    (s : Scale r n κ) (htp : 1 ≤ t) (E : Finset (Edge r)) :
    |Zpart ω T A B E H| ≤ (tiny κ 29)^t * Z ω T m.restL m.restR E := by
  unfold Z Zpart
  rw [mul_expect]
  apply le_trans (avg_abs _)
  refine expect_le_expect fun u _ => ?_
  rw [avg_pair_insert m.pinj m.qinj,mul_expect]
  apply le_trans (avg_abs _)
  refine expect_le_expect fun X _ => ?_
  rw [mul_expect]
  apply le_trans (avg_abs _)
  exact expect_le_expect fun Y _ => m.inner_bound ht good s htp E u X Y

end CrossMatch

end


end Ramsey.Signed

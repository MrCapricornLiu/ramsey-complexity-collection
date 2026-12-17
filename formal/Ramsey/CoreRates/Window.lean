module
public import Ramsey.CoreRates.Failures

/-! # The trimming window, cyclic energy and initial mark load -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreRates

open CoreMix CoreFlow CoreLocal
open CoreDrawScale (tol)
open ReserveJanson (polynomial_decay bucketSize cutoff fullSize largeError localFloor)
open scoped Topology

open Rates
variable {b : Rates} {m : ℕ} {u v c : ℝ}

theorem steps (h : Good b) :
    ∀ᶠ m : ℕ in atTop, 0 < (b.front m).steps ∧
    b.σ*m/8 ≤ ((b.front m).steps:ℝ) ∧ 4*((b.front m).steps:ℝ) ≤ b.σ*m := by
  have hu := h.sigma.1
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (8/b.σ)]
    with m hm
  have he := (div_le_iff₀ hu).mp hm
  have hi := Nat.floor_le (show 0 ≤ b.σ*(m:ℝ)/4 by positivity)
  have hj := Nat.lt_floor_add_one (b.σ*(m:ℝ)/4)
  change 0 < ⌊b.σ*(m:ℝ)/4⌋₊ ∧ _ ≤ (⌊b.σ*(m:ℝ)/4⌋₊:ℝ) ∧ 4*(⌊b.σ*(m:ℝ)/4⌋₊:ℝ) ≤ _
  exact ⟨Nat.floor_pos.mpr (by linarith),by linarith,by linarith⟩

theorem tilt_room (h : Good b) :
    ∀ᶠ m : ℕ in atTop,
      Room (3*m) (b.front m).steps b.χ (b.σ*m) b.ξ b.ν (b.budget m).init := by
  obtain ⟨hx,hx',_⟩ := h.cycles
  obtain ⟨hy,hy'⟩ := h.window
  have hν := h.partition.2.2.1
  have hs := h.sigma.1
  filter_upwards [steps h,(init_limit h).eventually_le_const hy,eventually_ge_atTop 1]
    with m ht he hm
  refine ⟨ht.1,ht.2.2,hx,by linarith only [hx',h.sigma.2],hy.le,h.partition.1.le,?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 2*((↑(3*m:ℕ):ℝ)+1)*(3*m:ℕ) ≤ 24*(m:ℝ)^2 := by push_cast; nlinarith
  have h2 : b.ξ+(b.budget m).init+3*b.ν ≤ 5*b.ξ := by linarith only [he,hν]
  have h3 := mul_le_mul_of_nonneg_right ht.2.1
    (by positivity : 0 ≤ b.σ*(m:ℝ)*b.χ^2)
  apply le_trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  linarith only [h3,mul_le_mul_of_nonneg_right hy' (sq_nonneg (m:ℝ)),
    mul_nonneg (sq_nonneg (m:ℝ)) hy.le]

theorem high (h : Good b) :
    ∀ᶠ m : ℕ in atTop, 2 * (b.ν + 12/((3*m:ℕ):ℝ)) ≤ b.ξ^4 := by
  have hn := h.partition.1
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4/b.ν),
    eventually_gt_atTop 0] with m hm hm'
  have he : 12/((3*m:ℕ):ℝ) ≤ b.ν := by
    rw [div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [(div_le_iff₀ hn).mp hm]
  linarith only [he,h.partition.2.2.2]

theorem headroom (h : Good b) (m : ℕ) :
    (1-b.d)*(m:ℝ) + b.σ*m + 4*b.χ*(3*m:ℕ) ≤ (1-8*b.σ)*m := by
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h.cycles.2.1 (Nat.cast_nonneg (α:=ℝ) m),
    congrArg (fun x : ℝ => x*(m:ℝ)) h.margin,
    mul_nonneg h.sigma.1.le (Nat.cast_nonneg (α:=ℝ) m)]

theorem floor_price (b : Rates) (m : ℕ) :
    localFloor m b.a * (b.budget m).H = 1 := by
  change rate (1-2*b.a) m * rate (-1+2*b.a) m = 1
  rw [rate_mul,show 1-2*b.a+(-1+2*b.a) = 0 by ring]
  simp [rate]

end Ramsey.CoreRates

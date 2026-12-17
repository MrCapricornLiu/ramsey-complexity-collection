module
public import Ramsey.CoreFlow.Construct

/-! # The forward bound from a prescribed order and initial potentials -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix
open Real (exp)

variable {I V : Type}
  {W B : Table I V} {k A η D θ τ L M H : ℝ} {x z : I → V} {p b : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I} {π : I → ℕ} {i j l : I}

variable [Fintype V]

variable [Fintype I]
local notation "n" => Fintype.card I
local notation "J" => exp (θ+4*(n:ℝ)*tilt θ)

theorem initial_pot (hθ : 0 ≤ θ) (hp : ∀ i, Dist (p i) H)
    (hm : ∀ j v, 0 < p j v → initial W B p π j v ≤ M) (L : ℝ) :
    pot W B p (fun _ _ => 0) π univ θ L ≤ (n:ℝ) * exp (tilt θ * M - θ * L) := by
  apply le_trans (b:=∑ _j : I, exp (tilt θ * M - θ * L))
  · apply sum_le_sum
    intro j _
    apply le_trans (b:=∑ v, p j v * exp (tilt θ * M - θ * L))
    · apply sum_le_sum
      intro v _
      unfold credit
      rcases ((hp j).nonneg v).eq_or_lt with hv|hv
      · simp [← hv]
      apply mul_le_mul_of_nonneg_left _ hv.le
      rw [Real.exp_le_exp,expo]
      have h : forecast W B p (before π univ j) j v ≤ M := hm _ _ hv
      linarith only [mul_le_mul_of_nonneg_left h (tilt_nonneg hθ)]
    rw [← sum_mul,(hp j).mass,one_mul]
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem draw : DrawGoal := by
  intro I V _ _ _ W B k η D θ τ L M H hW hk hη hD hc hθ ht ht' hl hh hlim p π hπ hp hm
  have ht0 := ht.le
  have hA := factor_ge ht0
  have hh' : H ≤ k := le_trans (le_mul_of_one_le_right hh
    (one_le_pow₀ hA)) (le_trans (le_mul_of_one_le_right (by
      have := zero_le_one.trans hA; positivity) (Real.one_le_rpow (by norm_num) hl)) hlim)
  have hs : Safe p (fun _ _ => 0) H L k univ :=
    ⟨fun j _ => ⟨(hp j).mass,(hp j).nonneg,fun v => ((hp j).atom v).trans hh'⟩,
      fun j _ v => by simpa using (hp j).atom v,fun _ _ _ _ => hl⟩
  let x := fun _ : I => Classical.arbitrary V
  obtain ⟨w,hw,he,ha⟩ := construct hW hc (by positivity) hθ ht0 ht' hπ x hs hh
    (by rw [card_univ]; exact hlim)
  refine ⟨x,w,hw,?_,fun z hz i => by simpa using ha z hz i (mem_univ _)⟩
  rw [sub_le_comm,deficit,le_div_iff₀ ht,mul_comm]
  rw [debt,card_univ] at he
  apply he.trans
  have hr := zero_le_one.trans (swell_ge hθ ht0 (Fintype.card I))
  exact mul_le_mul_of_nonneg_left (add_le_add_left (initial_pot hθ hp hm L) _) (by positivity)

end Ramsey.CoreFlow

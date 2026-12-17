module
public import Ramsey.Transversal.OrderBase
public import Ramsey.Transversal.OrderMoment

/-! # Select a feasible priority vector by tilting the preliminary order -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal
namespace OrderProof

variable {I U : Type} [Fintype I] [Fintype U] [Nonempty U]
  {b : I → I → ℝ} {m L κ η : ℝ}

/-- Under density f / E f, the mean of f is at least its original mean. -/
theorem tilted_cost (f : U → ℝ) (h : 0 < 𝔼 u, f u) :
    (𝔼 u, f u / (𝔼 v, f v) * (1 - f u)) ≤ 1 - (𝔼 v, f v) := by
  let Z := 𝔼 v, f v
  have hv : 0 ≤ 𝔼 u, (f u - Z)^2 := expect_nonneg fun _ _ => sq_nonneg _
  simp_rw [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const] at hv
  change 0 ≤ (𝔼 u, f u^2) - 2*Z*Z + Z^2 at hv
  have he (u : U) : f u / Z * (1 - f u) = (f u - f u^2)/Z := by ring
  change (𝔼 u, f u / Z * (1 - f u)) ≤ 1-Z
  simp_rw [he,← expect_div,expect_sub_distrib]
  rw [div_le_iff₀ h]
  change Z - (𝔼 u, f u^2) ≤ (1 - Z)*Z
  linarith only [hv]

variable [Nonempty I]

/-- Combine the exponential scores and the total cost in a single
strict mean inequality. Its witness necessarily has positive density. -/
theorem Experiment.select (E : Experiment I U m L κ)
    (hm : 0 < m) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hη : 0 < η)
    (hrisk : Fintype.card I * exp (-(κ^3*m/64)) + (1-1/L)/η < 1) :
    ∃ x : I → U, (∀ i, κ ≤ E.F i (x i)) ∧
      (∑ i, (1-E.F i (x i))) ≤ η * Fintype.card I ∧
      ∀ i, (∑ j, E.X i (x i) j (x j)) ≤ 1-E.F i (x i)-κ/2 := by
  let C := η * Fintype.card I
  let A := fun x => ∑ i, E.score i x
  let B := fun x : I → U => ∑ i, (1-E.F i (x i))
  have hc : 0 < C := by unfold C; positivity
  have ha : (𝔼 x, E.mass x * A x) ≤ Fintype.card I * exp (-(κ^3*m/64)) := by
    unfold A
    simp_rw [mul_sum]
    rw [expect_sum_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => E.score_mean hm hκ hκ' i)
  have hb : (𝔼 x, E.mass x * B x) ≤ Fintype.card I * (1-1/L) := by
    unfold B
    simp_rw [mul_sum]
    rw [expect_sum_comm]
    have h (i : I) : (𝔼 x, E.mass x * (1-E.F i (x i))) ≤ 1-1/L :=
      (E.marginal i (fun u => 1-E.F i u)).trans_le (E.cost i)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)
  have htotal : (𝔼 x, E.mass x * (C*A x + B x)) < 𝔼 x, E.mass x * C := by
    have hr := mul_lt_mul_of_pos_left hrisk hc
    have he : C * ((1-1/L)/η) = Fintype.card I * (1-1/L) := by
      unfold C
      field_simp
    rw [mul_add,he,mul_one] at hr
    have eq (x : I → U) : E.mass x * (C*A x + B x) =
        C*(E.mass x*A x) + E.mass x*B x := by ring
    simp_rw [eq]
    rw [expect_add_distrib,← mul_expect,← expect_mul,E.mass_one,one_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hc.le) hb).trans_lt hr
  obtain ⟨x,_,hx⟩ := exists_lt_of_expect_lt_expect htotal
  have hx0 : E.mass x ≠ 0 := fun h => by simp [h] at hx
  have hx' : C*A x + B x < C := lt_of_mul_lt_mul_left hx (E.mass_nonneg x)
  have hscore (i : I) : 0 ≤ E.score i x := by unfold Experiment.score; positivity
  have ha0 : 0 ≤ A x := sum_nonneg fun _ _ => hscore _
  have hb0 : 0 ≤ B x := sum_nonneg fun _ _ => sub_nonneg.mpr (E.bounds _ _).2
  have ha1 : A x < 1 := lt_of_mul_lt_mul_left
    (show C*A x < C*1 by linarith only [hx',hb0]) hc.le
  refine ⟨x,fun i => E.active i _ (prod_ne_zero_iff.mp hx0 i (mem_univ _)),?_,?_⟩
  · exact (le_add_of_nonneg_left (mul_nonneg hc.le ha0)).trans hx'.le
  · intro i
    have hs : E.score i x < 1 :=
      (single_le_sum (f := fun j => E.score j x) (fun j _ => hscore j) (mem_univ i)).trans_lt ha1
    rw [Experiment.score,← exp_add,exp_lt_one_iff] at hs
    have ht : 0 < Experiment.τ κ m := by unfold Experiment.τ; positivity
    apply le_of_not_gt
    intro he
    linarith only [hs,mul_pos ht (sub_pos.mpr he)]

/-- Use the capacities as densities. A zero capacity is never selected
and its contribution is zero under the field convention for division. -/
theorem realize (hdiag : ∀ i, b i i = 0) (hb : ∀ i j, 0 ≤ b i j ∧ b i j ≤ 2/m)
    (hm : 0 < m) (hL : 0 < L) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hη : 0 < η)
    (hrisk : Fintype.card I * exp (-(κ^3*m/64)) + (1-1/L)/η < 1)
    (T : I → U → ℕ) (hT : ∀ i, 1/L ≤ 𝔼 u, fill κ (load b L T i u)) :
    Nonempty (Plan b κ η) := by
  let F := fun i u => fill κ (load b L T i u)
  let Z := fun i => 𝔼 u, F i u
  let p := fun i u => F i u / Z i
  let X := fun i u j v => if T i u ≤ T j v then b i j / F j v else 0
  have hZ (i : I) : 0 < Z i := lt_of_lt_of_le (by positivity : 0 < 1/L) (hT i)
  have hF (i : I) (u : U) : 0 ≤ F i u ∧ F i u ≤ 1 :=
    fill_range hκ (load_nonneg (fun i j => (hb i j).1) hL.le T i u)
  have active (i : I) (u : U) (h : p i u ≠ 0) :
      κ ≤ F i u ∧ F i u = 1-κ-load b L T i u :=
    fill_active (div_ne_zero_iff.mp h).1
  have cap (i : I) (u : U) (j : I) (v : U) :
      0 ≤ X i u j v ∧ X i u j v ≤ 2/(κ*m) := by
    unfold X
    split
    · refine ⟨div_nonneg (hb i j).1 (hF j v).1,?_⟩
      by_cases hf : F j v = 0
      · rw [hf,div_zero]
        positivity
      · have hmin : κ ≤ F j v := (fill_active hf).1
        calc
          _ ≤ (2/m)/F j v := div_le_div_of_nonneg_right (hb i j).2 (hF j v).1
          _ ≤ (2/m)/κ := div_le_div_of_nonneg_left (by positivity) hκ hmin
          _ = _ := by ring
    · exact ⟨le_rfl,by positivity⟩
  have cancel (i : I) (u : U) (j : I) (v : U) :
      p j v * X i u j v ≤ L * (b i j * hit (T i u) (T j v)) := by
    by_cases h : T i u ≤ T j v
    · simp only [X,hit,ite_eq_left h,mul_one]
      by_cases hf : F j v = 0
      · rw [hf,div_zero,mul_zero]
        exact mul_nonneg hL.le (hb i j).1
      · have he : p j v * (b i j / F j v) = b i j / Z j := by
          unfold p
          field_simp
        rw [he,div_le_iff₀ (hZ j)]
        have hnorm := (div_le_iff₀ hL).mp (hT j)
        change 1 ≤ Z j * L at hnorm
        linarith only [mul_le_mul_of_nonneg_left hnorm (hb i j).1]
    · simp [X,hit,h]
  have mean (i : I) (u : U) (h : p i u ≠ 0) :
      (∑ j, 𝔼 v, p j v * X i u j v) ≤ 1 - F i u - κ := by
    have ht : 1-F i u-κ = load b L T i u := by rw [(active i u h).2]; ring
    rw [ht,load,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_expect,mul_expect]
    exact expect_le_expect fun _ _ => cancel i u j _
  let E : Experiment I U m L κ :=
    { F := F
      p := p
      X := X
      nonneg := fun i u => div_nonneg (hF i u).1 (hZ i).le
      normal := by
        intro i
        unfold p
        rw [← expect_div]
        exact div_self (hZ i).ne'
      bounds := hF
      active := fun i u h => (active i u h).1
      cost := fun i => (tilted_cost (F i) (hZ i)).trans (sub_le_sub_left (hT i) 1)
      diag := by simp [X,hdiag]
      cap := cap
      mean := mean }
  obtain ⟨x,hlo,hcost,hin⟩ := E.select hm hκ hκ' hη hrisk
  exact ⟨⟨fun i => T i (x i),fun i => F i (x i),hlo,fun i => (hF i _).2,hcost,hin⟩⟩

end OrderProof

theorem order : OrderGoal := by
  intro I _ _ b m β L κ η hdiag hsymm hb hB hm _ hL hκ hκ' hη hslack hrisk
  have hL0 : 0 < L := zero_lt_one.trans hL
  obtain ⟨H,hH⟩ := exists_nat_gt (2 * (Fintype.card I:ℝ) * L / κ)
  have hH0 : (0:ℝ) < H := lt_trans (by positivity) hH
  let : NeZero H := ⟨(show 0 < H by exact_mod_cast hH0).ne'⟩
  obtain ⟨T,hT⟩ := OrderProof.preliminary hdiag hsymm hb hB hm hL0 hκ hslack H hH
  exact OrderProof.realize hdiag hb (zero_lt_one.trans_le hm) hL0 hκ hκ' hη hrisk T hT

end Ramsey.Transversal

module
public import Ramsey.Mass.Correct
public import Ramsey.Mass.Select

@[expose] public section

/-! # Two priorities and an embedding from a bound on total density -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

variable {I V : Type} [Fintype I] [Fintype V] {D : I → I → V → V → Prop} {δ L K B : ℝ}
    (A : Table D δ)

omit [Fintype I] in
theorem rate_le (i j : I) :
    (𝔼 y, rate A i j y) ≤ (𝔼 x, 𝔼 y, flag (D i j x y)) + δ := by
  have ht := (A i j).cut 1 zero_le_one (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [one_mul] at ht
  have hu := le_trans (expect_le_expect (s:=univ) (fun x _ =>
    le_abs_self (𝔼 y, ((A i j).W x y-1)))) ht
  have he (x y : V) : (A i j).W x y-1 = (A i j).R x y - flag (D i j x y) := by
    rw [(A i j).eqn]
    ring
  simp_rw [he,expect_sub_distrib] at hu
  unfold rate
  rw [expect_comm]
  linarith only [hu]

/-- Spend at most L on each live vertex. Positions with mean cost above
L/4 are processed first and can use the entire vertex set. -/
theorem make_plan [Nonempty V] (hL : 0 < L) (hK : Real.exp (4*L) ≤ K)
    (ht : 4*(∑ j, ∑ i, 𝔼 y, rate A i j y) ≤ L^2) :
    Nonempty (Plan A K) := by
  let c (j : I) (y : V) := ∑ i, rate A i j y
  let q (j : I) := 𝔼 y, c j y
  let heavy := univ.filter (fun j => L/4 < q j)
  let live (j : I) (y : V) := j ∈ heavy ∨ c j y ≤ L
  let before (i j : I) := i ∈ heavy ∨ j ∉ heavy
  have hr (i j : I) (y : V) : 0 ≤ rate A i j y :=
    expect_nonneg fun x _ => (A i j).lo x y
  have hc (j : I) (y : V) : 0 ≤ c j y := sum_nonneg fun i _ => hr i j y
  have hsum : 4 * (∑ j, q j) ≤ L^2 := by
    simpa only [q,c,expect_sum_comm] using ht
  have hnum : (heavy.card:ℝ) ≤ L := by
    have hz : (∑ _ ∈ heavy, L/4) ≤ ∑ j, q j := by
      apply le_trans (b:=∑ j ∈ heavy, q j)
      · exact sum_le_sum fun j hj => ((mem_filter.mp hj).2).le
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        expect_nonneg fun y _ => hc j y
    rw [sum_const,nsmul_eq_mul] at hz
    apply le_of_mul_le_mul_right _ hL
    linarith only [hz,hsum]
  refine ⟨before,live,?_,?_,?_⟩
  · intro j
    by_cases hh : j ∈ heavy
    · simp [live,flag,hh]
      norm_num
    have hq : q j ≤ L/4 := le_of_not_gt fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩)
    have point (y : V) : L*(1-flag (live j y)) ≤ c j y := by
      by_cases hy : live j y
      · simpa [flag,hy] using hc j y
      · simpa [flag,hy] using (le_of_not_ge fun h => hy (Or.inr h) : L ≤ c j y)
    have hz : (𝔼 y, L*(1-flag (live j y))) ≤ L/4 :=
      le_trans (expect_le_expect fun y _ => point y) hq
    rw [← mul_expect,expect_sub_distrib,Fintype.expect_const] at hz
    apply le_of_mul_le_mul_left _ hL
    linarith only [hz]
  · intro S hs
    by_cases h : ∃ i ∈ S, i ∈ heavy
    · obtain ⟨i,hi,hh⟩ := h
      exact ⟨i,hi,fun _ _ => Or.inl hh⟩
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,hi,fun j hj => Or.inr (fun hh => h ⟨j,(mem_erase.mp hj).2,hh⟩)⟩
  intro j y hj
  refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))) hK
  by_cases hh : j ∈ heavy
  · have h1 (i : I) : rate A i j y ≤ 1 :=
      expect_le univ_nonempty fun x _ => ((A i j).rbox x y).2
    simp only [before,hh,not_true_eq_false,or_false,← sum_filter]
    rw [show univ.filter (fun i => i ∈ heavy) = heavy by ext; simp]
    exact le_trans (sum_le_sum fun i _ => h1 i) (by simpa using hnum)
  · simpa only [before,hh,not_false_eq_true,or_true,ite_true,c] using
      (show c j y ≤ L from hj.resolve_left hh)

theorem Pseudo.assignment [Nonempty V] {H : V → V → Prop} {T : ℕ}
    (hp : Pseudo H δ T) (hd : 0 < δ) (ht : 2 < (T:ℝ)*δ^2)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hL : 0 < L) (he : Real.exp (4*L) ≤ K)
    (hb : (Fintype.card I:ℝ)*K + Fintype.card I * error (Fintype.card I) B K δ < B/4)
    (hsym : ∀ i j x y, D i j x y → D j i y x)
    (hal : ∀ i j x y, D i j x y → ¬H x y)
    (hs : 4*((∑ j, ∑ i, 𝔼 x, 𝔼 y, flag (D i j x y)) + (Fintype.card I:ℝ)^2*δ) ≤ L^2) :
    ∃ f : I → V, ∀ i j, i ≠ j → ¬D i j (f i) (f j) := by
  let A : Table D δ := fun i j => Classical.choice (hp.correct hd ht (D i j) (hal i j))
  have hu := sum_le_sum (s:=univ) fun (j : I) _ =>
    sum_le_sum (s:=univ) fun (i : I) _ => rate_le A i j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at hu
  obtain ⟨P⟩ := make_plan A hL he (by linarith only [hu,hs])
  exact Plan.assignment hB hK hd.le hsym hb P

end Ramsey.Mass

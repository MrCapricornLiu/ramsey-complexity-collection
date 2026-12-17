module
public import Ramsey.CoreFlow.Support

/-! # Accumulating an exceptional conditional probability over a finite path -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B : Table I V} {k A η D : ℝ} {x z : I → V} {p : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I}

def risk (n r : ℕ) (χ : ℝ) := (n.choose r : ℝ) * χ^r

theorem risk_succ (n r : ℕ) (χ : ℝ) :
    risk (n+1) (r+1) χ = risk n (r+1) χ + χ * risk n r χ := by
  unfold risk
  rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

omit [Fintype I] in
theorem two_errors {s b : Finset V} {χ l u : ℝ} {p f : V → ℝ} (hp : Dist p k)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hb : (∑ y ∈ b, p y) ≤ χ)
    (hg : ∀ y ∈ s, y ∉ b → f y ≤ l) (ht : ∀ y ∈ s, f y ≤ u) :
    (∑ y ∈ s, p y * f y) ≤ l + χ * u := by
  have he : (∑ y ∈ s, p y * f y) ≤
      ∑ y ∈ s, (p y * l + if y ∈ b then p y * u else 0) := by
    apply sum_le_sum
    intro y hy
    split
    · exact (mul_le_mul_of_nonneg_left (ht y hy) (hp.nonneg y)).trans
        (le_add_of_nonneg_left (mul_nonneg (hp.nonneg y) hl))
    rename_i h
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (hg y hy h) (hp.nonneg y)
  apply he.trans
  rw [sum_add_distrib,← sum_filter,← sum_mul,← sum_mul]
  have h := (sum_le_univ_sum_of_nonneg (s:=s) hp.nonneg).trans hp.mass.le
  exact add_le_add (mul_le_of_le_one_left hl h)
    (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
      (show s.filter (· ∈ b) ⊆ b from fun _ hy => (mem_filter.mp hy).2)
      (fun y _ _ => hp.nonneg y)).trans hb) hu)

def BoundedGrowth (Z : Finset I → (I → V) → ℝ) (R k η χ : ℝ) :=
  ∀ (T : Finset I) (x : I → V) (i : I), i ∈ T →
    ∀ p : V → ℝ, Dist p k → ∀ H : ℝ, R ≤ H → Z T x ≤ H →
    ∃ b : Finset V, (∑ y ∈ b, p y) ≤ χ ∧
      (∀ y ∉ b, Z (T.erase i) (Function.update x i y) ≤ (1+η)*H) ∧
      (∀ y, Z (T.erase i) (Function.update x i y) ≤ 2*H)

theorem growth {Z : Finset I → (I → V) → ℝ} {R χ : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hc : 0 ≤ χ) (hb : BoundedGrowth Z R k η χ)
    (h : Flow W k A S x p w) (r : ℕ) (H C : ℝ)
    (ht : R ≤ H) (hx : Z S x ≤ H) (hcut : H*(1+η)^S.card * 2^r ≤ C) :
    event w (fun z => C < Z ∅ z) ≤ risk S.card (r+1) χ := by
  induction h generalizing r H with
  | done x q =>
    have h' : Z ∅ x ≤ C := hx.trans (le_trans (by
      rw [card_empty,pow_zero,mul_one]
      exact le_mul_of_one_le_right (hR.trans ht) (one_le_pow₀ (by norm_num))) hcut)
    unfold event
    rw [sum_eq_single_of_mem x (mem_univ x)]
    · simp [risk,point,flag,not_lt.mpr h']
    intro z _ h
    simp [point,flag,h]
  | @step S x p i hi hp s q w dom tail ih =>
    have hH := hR.trans ht
    have ht₁ : H ≤ (1+η)*H := le_mul_of_one_le_left hH (by linarith)
    have ht₂ : H ≤ 2*H := by linarith
    obtain ⟨b,hb,hg,ha⟩ := hb _ x _ hi _ (hp i hi) H ht hx
    rw [event_mix,← card_erase_add_one hi,risk_succ]
    rw [← card_erase_add_one hi,pow_succ] at hcut
    apply two_errors (hp i hi) (by unfold risk; positivity) (by unfold risk; positivity) hb
    · intro y hy h'
      exact ih _ hy r _ (ht.trans ht₁) (hg _ h') (by linarith only [hcut])
    intro y hy
    cases r with
    | zero =>
      simpa [risk] using (tail y hy).at_most (fun z => C < Z ∅ z)
    | succ r =>
      rw [pow_succ (n:=r)] at hcut
      refine ih _ hy r _ (ht.trans ht₂) (ha _) (le_trans ?_ hcut)
      have h' := mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ 2 * (1+η)^(S.erase i).card * 2^r by positivity)
      linarith only [h']

end Ramsey.CoreFlow

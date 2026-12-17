module
public import Ramsey.LowDistribution

@[expose] public section

/-! # A limitation of the sufficient condition

The same first moment applies to a distribution in which the detection
tests over the binary field all fail on the Ramsey outcomes. -/

noncomputable section
open Function
open scoped Classical BigOperators
namespace Ramsey.Parity

set_option synthInstance.maxSize 1024

variable {m d k : ℕ}

theorem low_mono (x : Fin k → Vert m) (hx : Injective x) (y : Bool) (hd : k ≤ 2^d) :
    (𝔼 g : LowSample m d, flag (MonoTuple g.val x y)) = ((2 : ℝ)⁻¹) ^ k.choose 2 := by
  have mono (g : RG m) : MonoTuple g x y ↔
      upperEdges (fun i j => g (x i) (x j)) = fun _ => y := by
    constructor
    · intro h
      funext p
      exact h.2 _ _ p.property.ne
    · intro h
      refine ⟨hx, fun i j hij => ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact congrFun h ⟨(i, j), hlt⟩
      · rw [edge, Bool.xor_comm]
        exact congrFun h ⟨(j, i), hgt⟩
  simp_rw [mono]
  refine (uniform_low x hx hd (fun b => flag (upperEdges b = fun _ => y))).trans ?_
  simpa only [Fintype.card_fin] using upperEdges_mass (ι := Fin k) (fun _ => y)

theorem low_first (hm : 2 ≤ m) (hd : 3*m ≤ 2^d) :
    (𝔼 g : LowSample m d, flag (RamseyBad (Positions m) g.val)) ≤ (1/2:ℝ)^m := by
  have h : (𝔼 g : LowSample m d, flag (RamseyBad (Positions m) g.val)) ≤
      (Fintype.card (Bool × (Positions m → Vert m)) : ℝ) * ((2:ℝ)⁻¹) ^ (3*m).choose 2 := by
    apply flag_union_bound _ (fun p g => MonoTuple g.val p.2 p.1)
    · rintro g ⟨x,y,h⟩
      exact ⟨(y,x),h⟩
    · rintro ⟨y,x⟩
      by_cases hx : Injective x
      · exact (low_mono x hx y hd).le
      · have hzero (g : RG m) : flag (MonoTuple g x y) = 0 := by
          simp [flag, MonoTuple, hx]
        simp_rw [hzero]
        rw [Finset.expect_const_zero]
        positivity
  apply h.trans
  have he : 1 + m * (3*m) + m ≤ (3*m).choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide), Nat.mul_sub_left_distrib,
      Nat.mul_one]
    have h : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
    apply Nat.le_sub_of_add_le
    nlinarith
  simp only [Positions, Vert, Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_fin, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_mul, inv_pow, ← div_eq_mul_inv, div_pow, one_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h' := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) he
  rwa [pow_add, pow_add, pow_one] at h'

/-- Ramsey outcomes exist. Every admissible test at this labeling fails
in the binary field, for all sufficiently large suffix lengths. -/
theorem limitation (hm : 2 ≤ m) :
    ∃ g : RG m, ¬ RamseyBad (Positions m) g ∧ LowGraph (Nat.clog 2 (3*m)) g ∧
      ∀ a b : ℕ, 16 ≤ b → Nat.clog 2 (3*m) ≤ b/32 →
        ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a),
          Injective p → ¬Tested K e p g := by
  let t := Nat.clog 2 (3*m)
  have hd : 3*m ≤ 2^t := Nat.le_pow_clog (by decide) _
  have he : (1/2:ℝ)^m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h : ∃ g : LowSample m t, ¬RamseyBad (Positions m) g.val := by
    by_contra! hn
    have h1 : (𝔼 g : LowSample m t, flag (RamseyBad (Positions m) g.val)) = 1 := by
      simp only [flag, hn, ↓reduceIte, Fintype.expect_const]
    exact he.not_ge (h1 ▸ low_first hm hd)
  obtain ⟨g,hg⟩ := h
  exact ⟨g.val,hg,sample_low g,fun _ _ hb h' e p hp => low_fails (sample_low g) hg e p hp hb h'⟩

end Ramsey.Parity

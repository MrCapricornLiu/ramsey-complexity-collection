module
public import Ramsey.Unary.Arithmetic

/-! # Uniform choices of exponents for the number of positions and list sizes -/
@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Unary

variable {α b c d z : ℝ} {k n a : ℕ}

lemma Large.pos (h : Large α d k) (hα : 2 < α) : 0 < (k:ℝ) := by
  by_contra! e
  have hk : (k:ℝ) = 0 := le_antisymm e (by positivity)
  linarith [h.1,show d*k = 0 by rw [hk,mul_zero]]

lemma Large.level_range (h : Large α d k) (hα : 2 < α) (hd' : d ≤ 1) :
    2 ≤ level α d k ∧ level α d k ≤ k := by
  have hden : 0 < 2*α := by linarith
  have hl : 1 ≤ d*k/(2*α) := (one_le_div hden).mpr h.1
  have hp := h.pos hα
  have hi : d*k/(2*α) < (k:ℝ) := by
    rw [div_lt_iff₀ hden,mul_comm d]
    exact mul_lt_mul_of_pos_left (by linarith) hp
  refine ⟨Nat.add_le_add_right ((Nat.one_le_floor_iff _).mpr hl) 1, ?_⟩
  exact Nat.add_one_le_iff.mpr (Nat.floor_lt (by linarith) |>.mpr hi)

lemma Large.power (h : Large α d k) (hα : 2 < α) (hd : 0 < d) (hn : 1 ≤ (n:ℝ)) :
    (n:ℝ)^(-d) ≤ (density α n k)^(2*level α d k-2) := by
  have hk := h.pos hα
  have ha : 0 < α := by linarith
  have hden : 0 < 2*α := by positivity
  unfold density
  rw [← rpow_mul_natCast (by positivity)]
  apply rpow_le_rpow_of_exponent_le hn
  let x := d*k/(2*α)
  have hw : 2*level α d k-2 = 2*⌊x⌋₊ := by simp [level,x,Nat.mul_add]
  rw [hw]
  push_cast
  have he : (⌊x⌋₊:ℝ) * (2*α) ≤ d*k := (le_div_iff₀ hden).mp
    (Nat.floor_le (by unfold x; positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith

lemma Large.risk_le (h : Large α d k) (hα : 2 < α) (hn : 1 ≤ (n:ℝ)) :
    risk n k (density α n k) ≤ 2/(n:ℝ) := by
  have hk := h.pos hα
  have hn' : (0:ℝ) < n := by linarith
  have he : (k:ℝ) + (-α/k)*(k.choose 2:ℝ) ≤ -1 := by
    rw [Nat.cast_choose_two]
    have hq : (-α/k)*((k:ℝ)*(k-1)/2) = -α*(k-1)/2 := by field_simp
    rw [hq]
    linarith [h.2]
  unfold risk density
  rw [← rpow_mul_natCast hn'.le,← rpow_natCast (n:ℝ) k, ← rpow_add hn']
  calc
    _ ≤ (n:ℝ)^(-1:ℝ) + 1/(n:ℝ) :=
      add_le_add (rpow_le_rpow_of_exponent_le hn he) (by gcongr; linarith)
    _ = _ := by rw [rpow_neg hn'.le,rpow_one]; ring

lemma cost_le (hα : 2 < α) (hb : 0 < b) (hn : 1 ≤ (n:ℝ)) :
    price α b d n k * ((n:ℝ)^(-b))^(level α d k) ≤ 1/2 := by
  have hn' : (0:ℝ) < n := by linarith
  have ha : 0 < 2*α := by linarith
  have h : d*k/(2*α) ≤ (level α d k:ℝ) := by
    unfold level
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have he : b*d*k/(2*α) + -b*(level α d k) ≤ 0 := by
    linarith [show b*d*k/(2*α) ≤ b*(level α d k) from
        (div_le_iff₀ ha).mpr (by linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp h) hb.le])]
  unfold price
  rw [← rpow_mul_natCast hn'.le,div_mul_eq_mul_div,← rpow_add hn']
  exact div_le_div_of_nonneg_right ((rpow_le_rpow_of_exponent_le hn he).trans_eq
    (rpow_zero _)) (by norm_num)

/-- The logarithmic overhead is uniform in the smaller parameters. -/
lemma log_room (hz : 0 ≤ z) (h : c+z < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (n:ℝ) ∧ 12*(n:ℝ)^c ≤ n ∧
      3072*(n:ℝ)^c*log ((n:ℝ)+1)*(n:ℝ)^z ≤ n := by
  let e := (1-c-z)/2
  have he : 0 < e := by unfold e; linarith
  have ht := ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (6144/e))
  filter_upwards [ht,eventually_ge_atTop (2:ℕ)] with n hn hn2
  change 6144/e ≤ (n:ℝ)^e at hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hp : (0:ℝ) < n := by linarith
  have hl : log ((n:ℝ)+1) ≤ 2*((n:ℝ)^e/e) := by
    apply le_trans (log_le_log (by positivity) (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith))
    rw [log_pow]
    push_cast
    gcongr
    exact log_le_rpow_div hp.le he
  have hs : 3072*(n:ℝ)^c*log ((n:ℝ)+1)*(n:ℝ)^z ≤ n := calc
    _ ≤ 3072*(n:ℝ)^c*(2*((n:ℝ)^e/e))*(n:ℝ)^z := by gcongr
    _ = (6144/e)*((n:ℝ)^c*(n:ℝ)^e*(n:ℝ)^z) := by ring
    _ ≤ (n:ℝ)^e*((n:ℝ)^c*(n:ℝ)^e*(n:ℝ)^z) := by gcongr
    _ = n := by
      simp only [← rpow_add hp]
      rw [show e + (c + e + z) = 1 by unfold e; ring,rpow_one]
  have hnv : 1 ≤ (n:ℝ)^z := one_le_rpow (by linarith) hz
  refine ⟨h2,?_,hs⟩
  calc
    _ ≤ 3072*(n:ℝ)^c*(1/2)*1 := by linarith [rpow_pos_of_pos hp c]
    _ ≤ 3072*(n:ℝ)^c*log ((n:ℝ)+1)*(n:ℝ)^z := by
      have hL := Room.half_le_log (show 1 ≤ n by omega)
      gcongr
    _ ≤ _ := hs

lemma make_room (hα : 2 < α) (hb : 0 < b) (hd : 0 < d) (hc : 0 ≤ c)
    (hz : 0 ≤ z) (he : b+c+d+z < 1) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (n:ℝ) ∧ 12*(n:ℝ)^c ≤ n ∧
      ∀ k a : ℕ, Large α d k → (k:ℝ) ≤ (n:ℝ)^c → (n:ℝ) ≤ 12*(a:ℝ)*(n:ℝ)^z →
      Room n k a (level α d k) (density α n k) ((n:ℝ)^(-b)) (price α b d n k) := by
  filter_upwards [log_room (c := c) (show 0 ≤ b+d+z by linarith) (by linarith)]
    with n hn
  obtain ⟨h2,h12,hscale⟩ := hn
  have h1 : (1:ℝ) ≤ n := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hnn : 1 ≤ n := by exact_mod_cast h1
  refine ⟨h2,h12,?_⟩
  intro k a hk hkn ha
  have hpk := hk.pos hα
  obtain ⟨hq,hqk⟩ := hk.level_range hα (by linarith)
  have hs : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by linarith)
  have hp : 0 < density α n k := rpow_pos_of_pos hn' _
  refine ⟨hnn,hs,hq,hp,rpow_le_one_of_one_le_of_nonpos h1
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hpk.le),
    rpow_pos_of_pos hn' _, rpow_le_one_of_one_le_of_nonpos h1 (by linarith),
    by unfold price; positivity, cost_le hα hb h1, ?_⟩
  have hq' : (level α d k:ℝ) ≤ (n:ℝ)^c := le_trans (by exact_mod_cast hqk) hkn
  have hL := Room.half_le_log hnn
  calc
    _ ≤ 256*(n:ℝ)^c*log ((n:ℝ)+1) := by gcongr
    _ ≤ (n:ℝ)^(-b)*a*(n:ℝ)^(-d) := by
      apply le_of_mul_le_mul_right _ (show 0 < (12:ℝ)*(n:ℝ)^(b+d+z) by positivity)
      calc
        _ = 3072*(n:ℝ)^c*log ((n:ℝ)+1)*(n:ℝ)^(b+d+z) := by ring
        _ ≤ (n:ℝ) := hscale
        _ ≤ 12*(a:ℝ)*(n:ℝ)^z := ha
        _ = _ := by
          nth_rw 1 [show z = -b + -d + (b+d+z) by ring]
          simp only [rpow_add hn']
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hk.power hα hd h1) (by positivity)

end Ramsey.Unary

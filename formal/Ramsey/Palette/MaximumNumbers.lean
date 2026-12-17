module
public import Ramsey.Palette.MaximumChallenge
public import Ramsey.Palette.Rate
public import Ramsey.MinimumNumbers

@[expose] public section

/-! # Attainment and uniform comparison with m log₂ L -/

noncomputable section
open BinaryRamsey Filter
open scoped Classical
namespace Ramsey.Palette.Maximum

variable {m L s q a w n : ℕ} {x y c : ℝ}

theorem worst {costs : Names m → Set ℕ}
    (hs : (witness m (partBits m) (Nat.log 2 L)).support.card ≤ L)
    (low : ∀ t ∈ costs (witness m (partBits m) (Nat.log 2 L)), x ≤ (t:ℝ))
    (high : ∀ u : Names m, u.support.card ≤ L → ∃ t ∈ costs u, (t:ℝ) ≤ y) :
    Worst L x y costs := by
  let allowed := Finset.univ.filter (fun u : Names m => u.support.card ≤ L)
  let f (u : Names m) := sInf (costs u)
  have hi (u) : u ∈ allowed ↔ u.support.card ≤ L := by simp [allowed]
  have least (u) (hu : u.support.card ≤ L) : IsLeast (costs u) (f u) := by
    obtain ⟨v,hv,_⟩ := high u hu
    exact ⟨Nat.sInf_mem ⟨v,hv⟩,fun _ ht => Nat.sInf_le ht⟩
  have hw := (hi _).mpr hs
  obtain ⟨u,hu,maximal⟩ := allowed.exists_max_image f ⟨_,hw⟩
  have h := (hi _).mp hu
  refine ⟨fun p hp => ⟨_,(least p hp).1⟩, low, f u,
    ⟨⟨u,h,least u h⟩,?_⟩,?_,?_⟩
  · rintro t ⟨v,hv,ht⟩
    exact (ht.2 (least v hv).1).trans (maximal v ((hi _).mpr hv))
  · exact (low _ (least _ hs).1).trans (Nat.cast_le.mpr (maximal _ hw))
  · obtain ⟨t,ht,hy⟩ := high u h
    exact (Nat.cast_le.mpr ((least u h).2 ht)).trans hy

def scale (m L : ℕ) := (m:ℝ) * Real.logb 2 L

theorem log_window (e : s = Nat.log 2 L) (hs : 1 ≤ s) :
    (s:ℝ) ≤ Real.logb 2 L ∧ Real.logb 2 L ≤ 2 * (s:ℝ) := by
  subst s
  have h₁ := Real.natLog_le_logb L 2
  have h₂ := Nat.lt_floor_add_one (Real.logb (↑(2:ℕ)) L)
  rw [Real.natFloor_logb_natCast] at h₂
  norm_num at h₁ h₂
  exact ⟨h₁,by linarith [show (1:ℝ) ≤ Nat.log 2 L by exact_mod_cast hs]⟩

theorem scale_window (e : s = Nat.log 2 L) (hs : 1 ≤ s) :
    (m:ℝ) ≤ (m:ℝ)*s ∧ (m:ℝ)*s ≤ scale m L ∧ scale m L ≤ 2*((m:ℝ)*s) := by
  obtain ⟨h,h'⟩ := log_window e hs
  have hn : (0:ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨le_mul_of_one_le_right hn (by exact_mod_cast hs),
    mul_le_mul_of_nonneg_left h hn,?_⟩
  unfold scale
  linarith [mul_le_mul_of_nonneg_left h' hn]

theorem degree_window (e : s = Nat.log 2 L) (hs : 1 ≤ s) :
    scale m L / 8192 ≤ ((m:ℝ)*s)/4096 ∧
    ((2*m+32*m*(s+1):ℕ):ℝ) ≤ 66 * scale m L := by
  obtain ⟨h,h',h''⟩ := scale_window (m:=m) e hs
  constructor
  · linarith
  · push_cast
    linarith

theorem node_window (e : s = Nat.log 2 L) (hs : 1 ≤ s) (hn : n ≤ 2^(32*m*(s+1))) :
    (n:ℝ) ≤ (2:ℝ)^(64 * scale m L) := by
  obtain ⟨h,h',_⟩ := scale_window (m:=m) e hs
  calc
    _ ≤ (2:ℝ)^(32*m*(s+1)) := by exact_mod_cast hn
    _ = (2:ℝ)^((32*m*(s+1):ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith

def coeff (q w : ℕ) := rate q ^ w / (8 * (cost q : ℝ) * w)
def factor (a q : ℕ) := min (1/2^41) (min (coeff 2 a/4) (coeff q ((q-1)*a)/4))

theorem positive (ha : 1 ≤ a) (hq : 2 ≤ q) : 0 < factor a q := by
  have hw : 0 < (q-1)*a := Nat.mul_pos (by omega) ha
  unfold factor coeff rate cost
  simp only [lt_min_iff]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem lower_bound (e : s = Nat.log 2 L) (hs : 1 ≤ s)
    (hc : 0 < c) (hm : 3 ≤ c * (m:ℝ)) (h : 4*c ≤ x)
    (hn : Real.exp (x * ((m:ℝ)*s)) ≤ 4 * (n:ℝ)) :
    (2:ℝ)^(c * scale m L) ≤ (n:ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := scale_window (m:=m) e hs
  apply Minimum.absorb_four (hm.trans (mul_le_mul_of_nonneg_left (h₁.trans h₂) hc.le)) _ hn
  calc
    2 * (c * scale m L) ≤ 2 * (c * (2*((m:ℝ)*s))) := by gcongr
    _ = 4*c*((m:ℝ)*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem parity (e : s = Nat.log 2 L) (hs : 1 ≤ s) (ha : 1 ≤ a) (hq : 2 ≤ q)
    (hm : 3 ≤ factor a q * (m:ℝ)) (hn : Real.exp ((m:ℝ)*s/2^39) ≤ 2*(n:ℝ)) :
    (2:ℝ)^(factor a q * scale m L) ≤ (n:ℝ) := by
  refine lower_bound (x:=1/2^39) e hs (positive ha hq) hm ?_ ?_
  · have h : factor a q ≤ 1/2^41 := min_le_left _ _
    linarith
  · rw [one_div,inv_mul_eq_div]
    linarith [show (0:ℝ) ≤ n by positivity]

theorem semantic {b : ℕ} (e : s = Nat.log 2 L) (hs : 1 ≤ s) (hc : 0 < c)
    (hm : 3 ≤ c * (m:ℝ)) (h : c ≤ coeff b w/4)
    (hn : Real.exp (exponent m s b w) ≤ 4*(n:ℝ)) :
    (2:ℝ)^(c * scale m L) ≤ (n:ℝ) := by
  apply lower_bound (x:=coeff b w) e hs hc hm (by linarith)
  rw [show coeff b w * ((m:ℝ)*s) = exponent m s b w by unfold coeff exponent; ring]
  exact hn

end Ramsey.Palette.Maximum

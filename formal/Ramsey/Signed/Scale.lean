module
public import Ramsey.Signed.Goal

/-! # Integer scales for the part size and error estimates -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

/-- Work with integer powers only. The parameter κ can be taken to be
the largest power of two with κ^4096 ≤ n. -/
structure Scale (r n κ : ℕ) : Prop where
  rows : 1 ≤ r
  large : 64 ≤ κ
  rk : 2^r ≤ κ
  lo : κ^4096 ≤ n
  hi : n ≤ κ^8192

def unitScale (n : ℕ) : ℕ := 2^(Nat.log 2 n / 4096)

def tiny (κ t : ℕ) : ℝ := 1 / (κ : ℝ)^t

theorem eventually_scale (L : ℕ) : ∀ᶠ n : ℕ in atTop, L ≤ unitScale n := by
  filter_upwards [eventually_ge_atTop (2^(4096*L))] with n hn
  have hle := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  exact (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by decide) (show L ≤ Nat.log 2 n / 4096 by omega))

theorem scale_of {n r : ℕ} (hl : 64 ≤ unitScale n) (hr : 1 ≤ r)
    (hn : 2^(4096*r) ≤ n) : Scale r n (unitScale n) := by
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨hr,hl,Nat.pow_le_pow_right (by decide) (by omega), ?_, ?_⟩
  · unfold unitScale
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hp.ne')
  · unfold unitScale
    rw [← pow_mul]
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans ?_
    exact Nat.pow_le_pow_right (by decide) (by omega)

variable {r n κ : ℕ}

theorem Scale.kpos (s : Scale r n κ) : 0 < κ :=
  lt_of_lt_of_le (by decide) s.large

theorem Scale.npos (s : Scale r n κ) : 0 < n :=
  lt_of_lt_of_le (pow_pos s.kpos _) s.lo

theorem Scale.k64 (s : Scale r n κ) : (64:ℝ) ≤ κ := by exact_mod_cast s.large
theorem Scale.k1 (s : Scale r n κ) : (1:ℝ) ≤ κ := le_trans (by norm_num) s.k64
theorem Scale.k0 (s : Scale r n κ) : (0:ℝ) < κ := lt_of_lt_of_le (by norm_num) s.k1
theorem Scale.k2 (s : Scale r n κ) : (2:ℝ) ≤ κ := le_trans (by norm_num) s.k64
theorem Scale.n0 (s : Scale r n κ) : (0:ℝ) < n := by exact_mod_cast s.npos
theorem Scale.nlo (s : Scale r n κ) : (κ:ℝ)^4096 ≤ n := by exact_mod_cast s.lo
theorem Scale.nhi (s : Scale r n κ) : (n:ℝ) ≤ (κ:ℝ)^8192 := by exact_mod_cast s.hi
theorem Scale.twor (s : Scale r n κ) : (2:ℝ)^r ≤ κ := by exact_mod_cast s.rk
theorem Scale.r_le (s : Scale r n κ) : r ≤ κ := Nat.lt_two_pow_self.le.trans s.rk
theorem Scale.rr (s : Scale r n κ) : (r:ℝ) ≤ κ := by exact_mod_cast s.r_le
theorem Scale.k_n (s : Scale r n κ) : κ ≤ n := by
  have hk := pow_le_pow_right₀ s.k1 (show 1 ≤ 4096 by decide)
  rw [pow_one] at hk
  exact_mod_cast (hk.trans s.nlo)

theorem Scale.base (s : Scale r n κ) {c : ℝ} (hc : 0 ≤ c) {m : ℕ}
    (hm : c ≤ 2^m) : c^r ≤ (κ:ℝ)^m := by
  refine (pow_le_pow_left₀ hc hm _).trans ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) s.twor _

theorem Scale.tiny_pos (s : Scale r n κ) (t : ℕ) : 0 < tiny κ t := by
  have := s.k0
  unfold tiny
  positivity

theorem Scale.tiny_bounded (s : Scale r n κ) (t : ℕ) : tiny κ t ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ s.k1)

theorem Scale.tiny_mono (s : Scale r n κ) {a b : ℕ} (h : a ≤ b) :
    tiny κ b ≤ tiny κ a :=
  one_div_le_one_div_of_le (pow_pos s.k0 _) (pow_le_pow_right₀ s.k1 h)

theorem tiny_mul (κ a b : ℕ) :
    tiny κ a * tiny κ b = tiny κ (a+b) := by
  unfold tiny
  rw [pow_add, one_div_mul_one_div]

theorem tiny_pow (κ a b : ℕ) :
    tiny κ a ^ b = tiny κ (a*b) := by
  unfold tiny
  rw [one_div_pow, pow_mul]

theorem Scale.pay (s : Scale r n κ) (a b : ℕ) :
    (κ:ℝ)^a * tiny κ (a+b) = tiny κ b := by
  have := s.k0
  unfold tiny
  rw [pow_add]
  field_simp

theorem Scale.spend (s : Scale r n κ) {a b c : ℕ} {x : ℝ}
    (hx : x ≤ (κ:ℝ)^a) (hc : a + b ≤ c) : x * tiny κ c ≤ tiny κ b := by
  refine (mul_le_mul_of_nonneg_right hx (s.tiny_pos _).le).trans ?_
  exact (mul_le_mul_of_nonneg_left (s.tiny_mono hc)
    (pow_nonneg s.k0.le _)).trans_eq (s.pay a b)


end Ramsey.Signed

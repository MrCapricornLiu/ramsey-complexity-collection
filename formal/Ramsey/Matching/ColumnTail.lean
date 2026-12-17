module
public import Ramsey.Matching.Witness
public import Ramsey.Matching.Moment

/-! # Moment parameters and independent-column amplification -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n κ : ℕ}

theorem state_dim (a : Scale s n κ) {k : ℕ} (hk : κ^4 ≤ k) :
    (Fintype.card (State s n) : ℝ) ≤ (κ:ℝ)^k := by
  refine le_trans ?_ (pow_le_pow_right₀ a.k1 ((scale_dim a).trans hk))
  rw [card_state, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_add, pow_one]
  apply mul_le_mul a.k2 _ (by positivity) a.k0.le
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) a.nhi _

theorem walk_budget (a : Scale s n κ) {k : ℕ} (hk : k ≤ κ^1024) :
    (↑(2*k : ℕ) : ℝ) * tiny κ 2048 ≤ tiny κ 500 ^ 2 := by
  rw [tiny_pow]
  refine a.spend (a := 1025) ?_ (by decide)
  have he : 2*k ≤ κ^1025 := (Nat.mul_le_mul_left 2 hk).trans (double_pow a (by decide))
  exact_mod_cast he

theorem cost_ratio (a : Scale s n κ) (k : ℕ) :
    tiny κ 499 ^ (2*k) / tiny κ (164*k) ^ 2 = tiny κ (670*k) := by
  rw [tiny_pow, tiny_pow, div_eq_iff (a.tiny_pos _).ne', tiny_mul,
    show 499 * (2*k) = 670*k + 164*k*2 by omega]

variable [NeZero n]

theorem unlucky_dyadic (a : Scale s n κ) {S : Side s n → Prop} (hS : 0 < dens S)
    (j : Fin s) {p : ℕ} (hl : κ^4 ≤ 2^p) (hu : 2^p ≤ κ^1024) :
    (𝔼 b, mark (unlucky S κ j b)) ≤ tiny κ (500 * 2^p) := by
  have hρ : 2 * tiny κ 500 ≤ tiny κ 499 :=
    a.spend (a := 1) (by rw [pow_one]; exact a.k2) (by decide)
  have hsize : Fintype.card (State s n) * tiny κ (164 * 2^p) ≤ tiny κ 162 ^ (2^p) := by
    rw [tiny_pow]
    exact a.spend (state_dim a hl) (by omega)
  have ht := (light_kernel hS (a.tiny_pos 2048).le j).tail
    (a.tiny_pos _).le (a.tiny_pos _) hρ (walk_budget a hu)
    (a.tiny_pos _).le (a.tiny_pos _) hsize
  rw [cost_ratio a] at ht
  have hd := pow_le_pow_left₀ (by positivity) (state_dim a hl) 2
  rw [← pow_mul] at hd
  convert ht.trans (a.spend (b := 500 * 2^p) hd (by omega)) using 1
  unfold unlucky
  congr 1
  ext
  simp

omit [NeZero n] in
theorem unit_pow (n m : ℕ) : (unitScale n)^m = 2^(Nat.log 2 n / 4096 * m) :=
  (pow_mul 2 _ _).symm

omit [NeZero n] in
theorem unit_dim (a : Scale s n (unitScale n)) {m l : ℕ} (h : m ≤ l) :
    (unitScale n)^m ≤ 2^(Nat.log 2 n / 4096 * l) := by
  rw [← unit_pow]
  exact Nat.pow_le_pow_right a.kpos h

theorem unlucky_tail (a : Scale s n (unitScale n)) {S : Side s n → Prop}
    (hS : 0 < dens S) (j : Fin s) :
    (𝔼 b, mark (unlucky S (unitScale n) j b)) ≤ tiny (unitScale n) (500 * (unitScale n)^1024) := by
  let p := Nat.log 2 n / 4096 * 1024
  have hp : (unitScale n)^1024 = 2^p := unit_pow n 1024
  rw [hp]
  apply unlucky_dyadic a hS j
  · exact unit_dim a (by decide : 4 ≤ 1024)
  · exact hp.ge

omit [NeZero n] in
theorem columns_independent (P : (Fin n → Bool) → Prop) (U : Finset (Fin n)) :
    (𝔼 R : Panel n, mark (∀ z ∈ U, P (column R z))) =
      (𝔼 b, mark (P b))^U.card := by
  have inv : Involutive (column (n := n)) := fun _ => rfl
  have he := Fintype.expect_equiv inv.toPerm
    (fun R => mark (∀ z ∈ U, P (column R z)))
    (fun R => mark (∀ z ∈ U, P (R z))) (fun _ => rfl)
  rw [he]
  simp_rw [mark_all]
  rw [avg_product (fun z b => mark (z ∈ U → P b))]
  have hf (z : Fin n) : (𝔼 b, mark (z ∈ U → P b)) =
      if z ∈ U then (𝔼 b, mark (P b)) else 1 := by
    by_cases hz : z ∈ U <;> simp [hz]
  simp_rw [hf]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

theorem frequent_set (a : Scale s n κ) {S : Side s n → Prop} {j : Fin s}
    {R : Panel n} (h : frequent S κ j R) :
    ∃ U : Finset (Fin n), n ≤ κ^162 * U.card ∧ ∀ z ∈ U, unlucky S κ j (column R z) := by
  let U := univ.filter fun z => unlucky S κ j (column R z)
  refine ⟨U, ?_, fun z hz => (mem_filter.mp hz).2⟩
  rw [frequent, Fintype.expect_eq_sum_div_card, mark_sum, Fintype.card_subtype,
    Fintype.card_fin, tiny, div_le_div_iff₀ (pow_pos a.k0 _) a.n0, one_mul, mul_comm] at h
  exact_mod_cast h

omit [NeZero n] in
theorem many_gain {B : ℕ} (h : n ≤ κ^162 * B) :
    κ^862 * n ≤ 500 * κ^1024 * B := by
  calc
    κ^862 * n ≤ κ^862 * (κ^162 * B) := Nat.mul_le_mul_left _ h
    _ = κ^1024 * B := by rw [← Nat.mul_assoc, ← pow_add]
    _ ≤ 500 * κ^1024 * B :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

omit [NeZero n] in
theorem panel_spend (a : Scale s n κ) :
    (Fintype.card (Finset (Fin n)) : ℝ) * tiny κ (κ^862 * n) ≤ tiny κ (κ^800 * n) := by
  rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine a.spend (pow_le_pow_left₀ (by norm_num) a.k2 n) ?_
  have he := Nat.mul_le_mul_right n (double_pow a (by decide : 800 < 862))
  rw [Nat.mul_assoc] at he
  have hp : n ≤ κ^800 * n := Nat.le_mul_of_pos_left _ (pow_pos a.kpos _)
  omega

theorem frequent_tail (a : Scale s n (unitScale n)) {S : Side s n → Prop}
    (hS : 0 < dens S) (j : Fin s) :
    (𝔼 R : Panel n, mark (frequent S (unitScale n) j R)) ≤
      tiny (unitScale n) ((unitScale n)^800 * n) := by
  let P (U : Finset (Fin n)) (R : Panel n) :=
    n ≤ (unitScale n)^162 * U.card ∧ ∀ z ∈ U, unlucky S (unitScale n) j (column R z)
  have hp (U : Finset (Fin n)) : (𝔼 R, mark (P U R)) ≤ tiny (unitScale n) ((unitScale n)^862 * n) := by
    by_cases hu : n ≤ (unitScale n)^162 * U.card
    · simp only [P, hu, true_and]
      rw [columns_independent]
      refine (pow_le_pow_left₀ (expect_nonneg fun _ _ => mark_nonneg _)
        (unlucky_tail a hS j) U.card).trans ?_
      rw [tiny_pow]
      exact a.tiny_mono (many_gain hu)
    · simp only [P, hu, false_and, mark_not not_false, Fintype.expect_const]
      exact (a.tiny_pos _).le
  exact (mark_union _ P (fun _ => frequent_set a) hp).trans (panel_spend a)

end Ramsey.Matching

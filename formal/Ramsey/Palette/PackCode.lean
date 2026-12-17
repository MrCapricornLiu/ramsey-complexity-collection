module
public import Ramsey.Palette.PackStep

@[expose] public section

/-! # A greedy binary code of prescribed size

The table stores both the old centre set and the assignment of indices.
The construction uses the weight bound to enforce the distance constraint
after each insertion.
-/

open Finset Function
namespace Ramsey.Palette.Pack

variable {a d t : ℕ}

/-- A sufficient condition to construct `2 ^ d` words at pairwise distance above `t`. -/
def Feasible (a d t : ℕ) : Prop :=
  33 ^ a * (2 ^ d - 1) < 2 ^ a * 32 ^ (a - t)

/-- Using `33 ^ 20 ≤ 2 * 32 ^ 20` gives a linear sufficient condition. -/
theorem feasible_of_le (h : 20 * d + a + 100 * t ≤ 20 * a) : Feasible a d t := by
  have hu : 33 ^ a * 2 ^ d ≤ 2 ^ a * 32 ^ (a - t) := by
    apply (Nat.pow_le_pow_iff_left (n := 20) (by decide)).mp
    calc
      (33 ^ a * 2 ^ d) ^ 20 = (33 ^ 20) ^ a * 2 ^ (d * 20) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm a]
      _ ≤ (2 * 32 ^ 20) ^ a * 2 ^ (d * 20) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ ((1 + 5 * 20) * a + d * 20) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_succ', ← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((a + 5 * (a - t)) * 20) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ a * 32 ^ (a - t)) ^ 20 := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) hu

/-- Length `a` supports `2 ^ d` labels at distance above `⌊a / 32⌋`. -/
theorem feasible (hd : d + a / 4 ≤ a) : Feasible a d (a / 32) := by
  by_cases ha : a < 4
  · have hd' : d ≤ a := by omega
    have hh : 2 ^ d - 1 ≤ 2 ^ a - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hd') _
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hh)
    interval_cases a <;> decide
  exact feasible_of_le (by omega)

/-- No old centre can be within distance `t` of the new one. -/
theorem newCenter_distance (h : Feasible a d t) {S : Finset (Fin a → Bool)}
    (hS : S.card < 2 ^ d) {c : Fin a → Bool} (hc : c ∈ S) :
    t < hammingDist c (newCenter S) := by
  by_contra! hclose
  apply Nat.not_le_of_lt h
  calc
    _ ≤ 2 ^ a * 32 ^ (a - hammingDist c (newCenter S)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hclose _))
    _ ≤ 33 ^ a * S.card := newCenter_bound S hc
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- After `n` insertions the first `n` entries store the centres in order. -/
def table (a n : ℕ) : Finset (Fin a → Bool) × (ℕ → Fin a → Bool) :=
  n.fold (fun i _ (old : Finset (Fin a → Bool) × (ℕ → Fin a → Bool)) =>
    let word := fill old.1 a
    let x := word.get
    (insert x old.1, update old.2 i x))
    (∅, fun _ _ => false)

theorem table_zero (a : ℕ) :
    table a 0 = (∅, fun _ _ => false) := by simp [table]

theorem table_succ (a n : ℕ) :
    table a (n + 1) =
      (let old := table a n
       let word := fill old.1 a
       let x := word.get
       (insert x old.1, update old.2 n x)) := by
  rw [table, Nat.fold_succ]
  rfl

private theorem table_valid (h : Feasible a d t) (n : ℕ) (hn : n ≤ 2 ^ d) :
    (table a n).1.card ≤ n ∧
    (∀ i < n, (table a n).2 i ∈ (table a n).1) ∧
    ∀ i j, i < j → j < n → t < hammingDist ((table a n).2 i) ((table a n).2 j) := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    have hprev : n < 2 ^ d := hn
    obtain ⟨hcard, hmem, hdist⟩ := ih hprev.le
    rw [table_succ]
    dsimp only
    refine ⟨(card_insert_le _ _).trans (Nat.succ_le_succ hcard), ?_, ?_⟩
    · intro i hi
      by_cases he : i = n
      · subst i
        simp
      rw [update_of_ne he]
      exact mem_insert_of_mem (hmem i (by omega))
    · intro i j hij hj
      rw [update_of_ne (by omega : i ≠ n)]
      by_cases he : j = n
      · subst j
        rw [update_self]
        exact newCenter_distance h (hcard.trans_lt hprev) (hmem i hij)
      rw [update_of_ne he]
      exact hdist i j hij (by omega)

/-- Read the computed centres in order. -/
def code (a d : ℕ) : Fin (2 ^ d) → Fin a → Bool :=
  let C := (table a (2 ^ d)).2
  fun i => C i.val

/-- Distinct indices address centres farther apart than `t`. -/
theorem code_distance (h : Feasible a d t) {i j : Fin (2 ^ d)} (hne : i ≠ j) :
    t < hammingDist (code a d i) (code a d j) := by
  have hdist := (table_valid h _ le_rfl).2.2
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact hdist _ _ hlt j.isLt
  · rw [hammingDist_comm]
    exact hdist _ _ hgt i.isLt

end Ramsey.Palette.Pack

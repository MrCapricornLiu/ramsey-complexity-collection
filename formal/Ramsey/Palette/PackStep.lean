module
public import Ramsey.Palette.Ball

@[expose] public section

/-! # Selecting the next centre one bit at a time

For a fixed prefix, assign each existing centre weight 32 raised to the
number of agreements on the assigned coordinates. The two extensions of
a prefix have total weight 33 times that of the prefix. Keeping the lighter
extension controls the total weight of the completed word.
-/

open Finset Function
namespace Ramsey.Palette.Pack

variable {a : ℕ}

/-- The total weight of the old centres on the coordinates in `T`. -/
def weight (S : Finset (Fin a → Bool)) (T : Finset (Fin a)) (x : Fin a → Bool) : ℕ :=
  ∑ c ∈ S, 32 ^ (T.filter fun i => c i = x i).card

/-- Exactly one of the two possible new bits multiplies any given centre's weight by 32. -/
theorem weight_split (S : Finset (Fin a → Bool)) (T : Finset (Fin a))
    (x : Fin a → Bool) (i : Fin a) (hi : i ∉ T) :
    weight S (insert i T) (update x i false) + weight S (insert i T) (update x i true) =
      33 * weight S T x := by
  unfold weight
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro c _
  have he (b : Bool) :
      (T.filter fun j => c j = update x i b j) = (T.filter fun j => c j = x j) := by
    apply filter_congr
    intro j hj
    rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
  have hi' : i ∉ T.filter (fun j => c j = x j) := notMem_mono (filter_subset _ _) hi
  rw [filter_insert, filter_insert, he, he, update_self, update_self]
  cases c i <;> simp [card_insert_of_notMem hi', pow_succ] <;> omega

/-- Set the next bit to minimise the weight on the enlarged domain. -/
def improve (S : Finset (Fin a → Bool)) (T : Finset (Fin a))
    (x : Fin a → Bool) (i : Fin a) : Vector Bool a :=
  let y := update x i false
  let z := update x i true
  if weight S (insert i T) y ≤ weight S (insert i T) z then Vector.ofFn y else Vector.ofFn z

private theorem improve_le (S : Finset (Fin a → Bool)) (T : Finset (Fin a))
    (x : Fin a → Bool) (i : Fin a) (hi : i ∉ T) :
    2 * weight S (insert i T) (improve S T x i).get ≤ 33 * weight S T x := by
  rw [← weight_split S T x i hi]
  unfold improve
  dsimp only
  have he (y : Fin a → Bool) : (Vector.ofFn y).get = y := funext (Vector.get_ofFn y)
  split <;> rw [he] <;> omega

/-- The first `n` positions of a block of length `a`. -/
def initial (a n : ℕ) := (univ : Finset (Fin a)).filter fun i => i.val < n

/-- The greedy assignment after the first `n` steps, padded by false bits.
Materialise each prefix so that coordinate lookups do not repeat the earlier steps. -/
def fill (S : Finset (Fin a → Bool)) (n : ℕ) : Vector Bool a :=
  n.fold (fun i _ (x : Vector Bool a) =>
    if h : i < a then improve S (initial a i) x.get ⟨i, h⟩ else x)
    (Vector.replicate a false)

theorem fill_zero (S : Finset (Fin a → Bool)) :
    fill S 0 = Vector.replicate a false := by simp [fill]

theorem fill_succ (S : Finset (Fin a → Bool)) (n : ℕ) :
    fill S (n + 1) =
      (let x := fill S n
       if h : n < a then improve S (initial a n) x.get ⟨n, h⟩ else x) := by
  rw [fill, Nat.fold_succ]
  rfl

/-- The weight stays at most the initial weight times `(33 / 2) ^ n` after `n` steps. -/
theorem fill_le (S : Finset (Fin a → Bool)) (n : ℕ) (hn : n ≤ a) :
    2 ^ n * weight S (initial a n) (fill S n).get ≤ 33 ^ n * S.card := by
  induction n with
  | zero => simp [initial, weight]
  | succ n ih =>
    have h : n < a := hn
    let i : Fin a := ⟨n, h⟩
    have hi : i ∉ initial a n := by simp [initial, i]
    have he : initial a (n + 1) = insert i (initial a n) := by
      ext j
      simp only [initial, mem_filter, mem_univ, true_and, mem_insert, i, Fin.ext_iff]
      omega
    rw [fill_succ, dite_eq_left h, he, pow_succ 2, pow_succ' 33, mul_assoc]
    calc
      _ ≤ 2 ^ n * (33 * weight S (initial a n) (fill S n).get) :=
        Nat.mul_le_mul_left _ (improve_le S _ _ i hi)
      _ = 33 * (2 ^ n * weight S (initial a n) (fill S n).get) := by ring
      _ ≤ 33 * (33 ^ n * S.card) := Nat.mul_le_mul_left _ (ih h.le)
      _ = _ := (mul_assoc _ _ _).symm

/-- Extend the prefix in increasing index order, choosing false on ties. -/
def newCenter (S : Finset (Fin a → Bool)) : Fin a → Bool := (fill S a).get

/-- Every old centre contributes its own term to the final upper bound. -/
theorem newCenter_bound (S : Finset (Fin a → Bool)) {c : Fin a → Bool} (hc : c ∈ S) :
    2 ^ a * 32 ^ (a - hammingDist c (newCenter S)) ≤ 33 ^ a * S.card := by
  have ht : initial a a = univ := by
    ext j
    simp [initial]
  have he : a - hammingDist c (newCenter S) =
      (univ.filter fun i => c i = newCenter S i).card := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => c i = newCenter S i)
    rw [card_univ, Fintype.card_fin] at h
    change _ + hammingDist c (newCenter S) = a at h
    omega
  have hb := fill_le S a le_rfl
  rw [ht] at hb
  rw [he]
  apply le_trans _ hb
  apply Nat.mul_le_mul_left
  exact single_le_sum (f := fun b => 32 ^ (univ.filter fun i => b i = newCenter S i).card)
    (fun _ _ => Nat.zero_le _) hc

end Ramsey.Palette.Pack

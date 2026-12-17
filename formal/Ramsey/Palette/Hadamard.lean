module
public import Ramsey.Palette.Ball

@[expose] public section

/-! # A separating partition from the binary Hadamard code

Use all linear Boolean functions as centres. Number the colours and the
coordinates by their little-endian bit vectors. A point takes the colour
of the first nearest centre, in increasing numerical order.
-/

open Finset Function
namespace Ramsey.Palette

variable {d : ℕ}

/-- Position zero is the least significant bit. -/
def bits (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight (fun _ => finTwoEquiv))

/-- The bit at index `i` is the parity of the quotient by `2 ^ i`. -/
theorem bits_apply (j : Fin (2 ^ d)) (i : Fin d) :
    bits d j i = decide (j.val / 2 ^ i.val % 2 = 1) := rfl

/-- The binary inner product, computed by reducing a sum of bits modulo two. -/
def hadamardBit (c v : Fin d → Bool) : Bool :=
  decide ((∑ i, (c i && v i).toNat) % 2 = 1)

/-- The truth table of the homogeneous linear Boolean function labelled by `c`. -/
def hadamardCenter (c : Fin d → Bool) (j : Fin (2 ^ d)) : Bool :=
  hadamardBit c (bits d j)

/-- Nearest-centre colouring. Ties go to the smallest binary label. -/
def hadamard (d : ℕ) (x : Fin (2 ^ d) → Bool) : Fin d → Bool :=
  bits d (((List.finRange (2 ^ d)).argmin
    (fun k => hammingDist (hadamardCenter (bits d k)) x)).getD 0)

private def toggle (i : Fin d) (v : Fin d → Bool) := update v i (!(v i))

private theorem toggle_inv (i : Fin d) : Involutive (toggle i) := by
  intro v
  simp [toggle]

private theorem hadamardBit_toggle (c v : Fin d → Bool) (i : Fin d) :
    hadamardBit c (toggle i v) = (hadamardBit c v ^^ c i) := by
  have hs : ∑ j ∈ univ.erase i, (c j && toggle i v j).toNat =
      ∑ j ∈ univ.erase i, (c j && v j).toNat := by
    refine sum_congr rfl ?_
    intro j hj
    rw [toggle, update_of_ne (mem_erase.mp hj).1]
  unfold hadamardBit
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => (c j && v j).toNat)
    (mem_univ i), hs, toggle, update_self]
  cases c i <;> cases v i <;> simp
  all_goals apply Bool.eq_iff_iff.mpr; simp; omega

/-- Different colours have centres at distance exactly half the block length. -/
theorem hadamardCenter_distance {a c : Fin d → Bool} (h : a ≠ c) :
    2 * hammingDist (hadamardCenter a) (hadamardCenter c) = 2 ^ d := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let p := fun j => hadamardCenter a j ≠ hadamardCenter c j
  let e := (bits d).trans (((toggle_inv i).toPerm _).trans (bits d).symm)
  have he : (univ.filter p).card = (univ.filter (fun j => ¬p j)).card := by
    apply card_equiv e
    intro j
    have hv : bits d (e j) = toggle i (bits d j) := (bits d).apply_symm_apply _
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold p hadamardCenter
    rw [hv, hadamardBit_toggle, hadamardBit_toggle]
    cases ha : a i <;> cases hc : c i <;> simp_all
  change 2 * (univ.filter p).card = _
  rw [two_mul, he]
  have ht := card_filter_add_card_filter_not (s := univ) p
  rw [he, card_univ, Fintype.card_fin] at ht
  exact ht

/-- The colour has least distance and, among equal-distance labels, least index. -/
theorem hadamard_spec (x : Fin (2 ^ d) → Bool) (c : Fin d → Bool) :
    hammingDist (hadamardCenter (hadamard d x)) x ≤ hammingDist (hadamardCenter c) x ∧
    (hammingDist (hadamardCenter (hadamard d x)) x = hammingDist (hadamardCenter c) x →
      (bits d).symm (hadamard d x) ≤ (bits d).symm c) := by
  let f := fun k => hammingDist (hadamardCenter (bits d k)) x
  have hm := List.mem_finRange ((bits d).symm c)
  unfold hadamard
  cases he : (List.finRange (2 ^ d)).argmin f with
  | none =>
    rw [List.argmin_eq_none.mp he] at hm
    contradiction
  | some k =>
    obtain ⟨-, hmin, htie⟩ := List.argmin_eq_some_iff.mp he
    refine ⟨?_, ?_⟩
    · simpa only [f, Equiv.apply_symm_apply, Option.getD_some] using hmin _ hm
    intro ht
    have hk : f ((bits d).symm c) ≤ f k := by
      simpa only [f, Equiv.apply_symm_apply, Option.getD_some] using le_of_eq ht.symm
    simpa only [Option.getD_some, Equiv.symm_apply_apply, Fin.le_def, List.idxOf_finRange]
      using htie _ hm hk

/-- The open ball of radius one quarter of the block length around each centre has its colour. -/
theorem hadamard_of_close (x : Fin (2 ^ d) → Bool) (c : Fin d → Bool)
    (h : 4 * hammingDist (hadamardCenter c) x < 2 ^ d) : hadamard d x = c := by
  by_contra hne
  have hdist := hadamardCenter_distance hne
  have hnear := (hadamard_spec x c).1
  have htri := hammingDist_triangle_right (hadamardCenter (hadamard d x)) (hadamardCenter c) x
  omega

/-- Every colour separates Reed--Muller words of degree below a quarter of the length. -/
theorem rich_hadamard_of_lt (d r : ℕ) (hr : 4 * r < 2 ^ d) (F : Type) [Field F] :
    Rich (hadamard d) (rm F r) := by
  intro c f hf h
  refine rm_ball hf (hadamardCenter c) ?_
  intro x hx
  exact h x (hadamard_of_close x c (by omega))

/-- The parameter used by the dimension bound `Ramsey.finrank_rm_le`. -/
theorem rich_hadamard (d : ℕ) (F : Type) [Field F] :
    Rich (hadamard d) (rm F (2 ^ d / 32)) := by
  apply rich_hadamard_of_lt
  have : 0 < 2 ^ d := Nat.two_pow_pos d
  omega

end Ramsey.Palette

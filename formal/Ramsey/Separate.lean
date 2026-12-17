module
public import Ramsey.MainBound

@[expose] public section
noncomputable section
namespace Ramsey.Parity
open scoped Classical BigOperators

variable {m k d : ℕ}

/-- For distinct points, exactly half the affine functions take equal values.
Adding a coordinate on which the two points differ toggles agreement. -/
private theorem count_agree {x y : Vert m} (hxy : x ≠ y) :
    (∑ q : V (Fin m) 1, 2 * (if q.val x = q.val y then 1 else 0 : ℕ)) =
      Fintype.card (V (Fin m) 1) := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hxy
  let t : V (Fin m) 1 := ⟨coord z, coord_V z⟩
  have ht : t.val x ≠ t.val y := by
    have bits : ∀ b c : Bool, b ≠ c →
        (if b then (1 : K) else 0) ≠ (if c then 1 else 0) := by decide
    exact bits _ _ hz
  let w (q : V (Fin m) 1) : ℕ := if q.val x = q.val y then 1 else 0
  have pair (q : V (Fin m) 1) : w q + w (Equiv.addRight t q) = 1 := by
    have toggle : ∀ a b c d : K, c ≠ d →
        (if a = b then 1 else 0 : ℕ) + (if a + c = b + d then 1 else 0) = 1 := by decide
    exact toggle (q.val x) (q.val y) _ _ ht
  calc
    _ = ∑ q : V (Fin m) 1, (w q + w (Equiv.addRight t q)) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp, ← two_mul, Finset.mul_sum]
    _ = _ := by
      simp only [pair]
      simp

/-- There is an affine function whose value at i is shared by at most half
of the remaining points. -/
private theorem halve (x : Fin k → Vert m) (hx : Function.Injective x) (i : Fin k)
    (S : Finset (Fin k)) (hi : i ∉ S) :
    ∃ q : V (Fin m) 1, 2 * (S.filter fun j => q.val (x i) = q.val (x j)).card ≤ S.card := by
  suffices h : (∑ q : V (Fin m) 1, 2 * (S.filter fun j => q.val (x i) = q.val (x j)).card) =
      ∑ _q : V (Fin m) 1, S.card by
    obtain ⟨q, -, hq⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h.le
    exact ⟨q, hq⟩
  calc
    _ = ∑ q : V (Fin m) 1, ∑ j ∈ S, 2 * (if q.val (x i) = q.val (x j) then 1 else 0 : ℕ) := by
      simp only [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
    _ = ∑ _j ∈ S, Fintype.card (V (Fin m) 1) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj => count_agree (hx.ne fun h => hi (h ▸ hj))
    _ = _ := by simp [Nat.mul_comm]

/-- The indicator that an affine function agrees with its value at the target
is itself affine over the two-element field. -/
private theorem agree_V (q : V (Fin m) 1) (x : Vert m) :
    (fun y => if q.val x = q.val y then (1 : K) else 0) ∈ V (Fin m) 1 := by
  have he : (fun y => if q.val x = q.val y then (1 : K) else 0) =
      (1 : Func (Fin m)) + q.val x • 1 + q.val := by
    funext y
    have h : ∀ a b : K, (if a = b then 1 else 0) = 1 + a * 1 + b := by decide
    exact h (q.val x) (q.val y)
  rw [he]
  exact Submodule.add_mem _ (Submodule.add_mem _ (one_V _ _)
    (Submodule.smul_mem _ _ (one_V _ _))) q.property

private theorem separate_off (x : Fin k → Vert m) (hx : Function.Injective x) (i : Fin k)
    (S : Finset (Fin k)) (hi : i ∉ S) (hs : S.card < 2 ^ d) :
    ∃ f ∈ V (Fin m) d, f (x i) = 1 ∧ ∀ j ∈ S, f (x j) = 0 := by
  induction d generalizing S with
  | zero =>
    have hempty : S = ∅ := Finset.card_eq_zero.mp (by simpa using hs)
    exact ⟨1, one_V _ _, rfl, by simp [hempty]⟩
  | succ d ih =>
    obtain ⟨q, hq⟩ := halve x hx i S hi
    let T := S.filter fun j => q.val (x i) = q.val (x j)
    have hiT : i ∉ T := fun h => hi (Finset.mem_filter.mp h).1
    have ht : T.card < 2 ^ d := by
      change 2 * T.card ≤ S.card at hq
      rw [pow_succ] at hs
      omega
    obtain ⟨f, hf, hfi, hfj⟩ := ih T hiT ht
    let g (y : Vert m) : K := if q.val (x i) = q.val y then 1 else 0
    refine ⟨f * g, mul_V hf (agree_V q (x i)), ?_, ?_⟩
    · simp [g, hfi]
    · intro j hj
      by_cases he : q.val (x i) = q.val (x j)
      · rw [Pi.mul_apply, hfj j (Finset.mem_filter.mpr ⟨hj, he⟩), zero_mul]
      · simp [g, he]

/-- On any set of at most 2^d distinct Boolean points, each point indicator
is the restriction of a function of degree at most d. -/
theorem separate (x : Fin k → Vert m) (hx : Function.Injective x) (hd : k ≤ 2 ^ d) (i : Fin k) :
    ∃ f ∈ V (Fin m) d, ∀ j, f (x j) = if j = i then 1 else 0 := by
  have hcard : (Finset.univ.erase i).card < 2 ^ d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hp : 0 < (2 : ℕ) ^ d := by positivity
    omega
  obtain ⟨f, hf, hfi, hfj⟩ :=
    separate_off x hx i (Finset.univ.erase i) (Finset.notMem_erase _ _) hcard
  refine ⟨f, hf, fun j => ?_⟩
  by_cases he : j = i
  · simpa [he] using hfi
  · simpa [he] using hfj j (by simp [he])

end Ramsey.Parity

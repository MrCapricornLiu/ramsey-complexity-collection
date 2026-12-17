module
public import Ramsey.Palette.PackCode
public import Ramsey.Palette.Hadamard

@[expose] public section

/-! # Deterministic separating partitions at general block lengths

Construct a binary code with the greedy weight rule and give each word
the least index of a nearest centre. When the minimum distance exceeds
`2 * r`, the disjoint closed balls of radius `r` are uniqueness sets over
every field.
-/

namespace Ramsey.Palette

variable {a d n r t : ℕ}

namespace Pack

/-- Scan a nonempty table of centres in increasing index order. -/
def nearest [NeZero n] (C : Fin n → Fin a → Bool) (x : Fin a → Bool) : Fin n :=
  ((List.finRange n).argmin (fun i => hammingDist (C i) x)).getD 0

/-- The first centre minimising distance is selected, including the tie convention. -/
theorem nearest_spec [NeZero n] (C : Fin n → Fin a → Bool) (x : Fin a → Bool) (i : Fin n) :
    hammingDist (C (nearest C x)) x ≤ hammingDist (C i) x ∧
    (hammingDist (C (nearest C x)) x = hammingDist (C i) x → nearest C x ≤ i) := by
  let f := fun k => hammingDist (C k) x
  have hm := List.mem_finRange i
  unfold nearest
  cases he : (List.finRange n).argmin f with
  | none =>
    rw [List.argmin_eq_none.mp he] at hm
    contradiction
  | some k =>
    obtain ⟨-, hmin, htie⟩ := List.argmin_eq_some_iff.mp he
    refine ⟨hmin _ hm, ?_⟩
    intro ht
    simpa only [Option.getD_some, Fin.le_def, List.idxOf_finRange] using
      htie _ hm (le_of_eq ht.symm)

end Pack

/-- The greedy code followed by nearest-centre decoding, with bit zero least significant. -/
def packed (a d : ℕ) (x : Fin a → Bool) : Fin d → Bool :=
  let tab := Pack.table a (2 ^ d)
  bits d (Pack.nearest (n := 2 ^ d) (fun i => tab.2 i.val) x)

/-- A point close enough to a centre receives that centre's label. -/
theorem packed_of_close (h : Pack.Feasible a d t) (c : Fin d → Bool) (x : Fin a → Bool)
    (hx : 2 * hammingDist (Pack.code a d ((bits d).symm c)) x ≤ t) :
    packed a d x = c := by
  change bits d (Pack.nearest (Pack.code a d) x) = c
  rw [← (bits d).apply_symm_apply c]
  apply congrArg
  by_contra hne
  have hsep := Pack.code_distance h hne
  have hmin := (Pack.nearest_spec (Pack.code a d) x ((bits d).symm c)).1
  have htri := hammingDist_triangle_right
    (Pack.code a d (Pack.nearest (Pack.code a d) x)) (Pack.code a d ((bits d).symm c)) x
  omega

/-- The geometric separation requirement suffices in every characteristic. -/
theorem rich_packed_of_feasible (h : Pack.Feasible a d t) (hr : 2 * r ≤ t)
    (F : Type) [Field F] : Rich (packed a d) (rm F r) := by
  intro c f hf hv
  refine rm_ball hf (Pack.code a d ((bits d).symm c)) ?_
  intro x hx
  exact hv x (packed_of_close h c x (by omega))

/-- A linear tradeoff between the label length and the degree. -/
theorem rich_packed_of_le (a d r : ℕ) (h : 20 * d + a + 200 * r ≤ 20 * a)
    (F : Type) [Field F] : Rich (packed a d) (rm F r) :=
  rich_packed_of_feasible (t := 2 * r) (Pack.feasible_of_le (by omega)) le_rfl F

/-- For labels of at most half the length, the degree matches `Ramsey.finrank_rm_le`. -/
theorem rich_packed_half (a d : ℕ) (hd : 2 * d ≤ a) (F : Type) [Field F] :
    Rich (packed a d) (rm F (a / 32)) :=
  rich_packed_of_le a d _ (by omega) F

/-- A uniform construction allowing labels of length up to `a - ⌊a / 4⌋`. -/
theorem rich_packed (a d : ℕ) (hd : d + a / 4 ≤ a) (F : Type) [Field F] :
    Rich (packed a d) (rm F (a / 64)) :=
  rich_packed_of_feasible (Pack.feasible hd) (by omega) F

/-- The same colouring works for all fields, including infinite fields. -/
theorem exists_rich_of_le (a d : ℕ) (hd : d + a / 4 ≤ a) :
    ∃ σ : (Fin a → Bool) → (Fin d → Bool), ∀ (F : Type) [Field F], Rich σ (rm F (a / 64)) :=
  ⟨packed a d, rich_packed a d hd⟩

/-- The half-length case at the smaller degree, expressed without naming the construction. -/
theorem exists_rich (a d : ℕ) (ha : 0 < a) (hd : 2 * d ≤ a) :
    ∃ σ : (Fin a → Bool) → (Fin d → Bool), ∀ (F : Type) [Field F], Rich σ (rm F (a / 64)) := by
  have h : d + a / 4 < a := by omega
  exact exists_rich_of_le a d h.le

end Ramsey.Palette

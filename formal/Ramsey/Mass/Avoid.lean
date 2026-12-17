module
public import Ramsey.Mass.Defs
public import Ramsey.Robust

@[expose] public section

/-! # An intrinsic property of a colored graph -/

noncomputable section
open scoped Classical BigOperators
open Finset BinaryRamsey
namespace Ramsey.Mass

variable {m : ℕ}

def Avoids (g : RG m) (c : Bool) (a : ℝ) : Prop :=
  ∀ D : Positions m → Positions m → Vert m → Vert m → Prop,
    (∀ i j x y, D i j x y → D j i y x) →
    (∀ i j x y, D i j x y → ¬(x ≠ y ∧ edge g x y = c)) →
    (∑ j, ∑ i, 𝔼 x, 𝔼 y, flag (D i j x y)) ≤ a →
    ∃ f : Positions m → Vert m, ∀ i j, i ≠ j → ¬D i j (f i) (f j)

/-- No extra exceptional set is needed for renaming vertices. -/
theorem Avoids.relabel {g h : RG m} {a : ℝ} {c : Bool}
    (ha : Avoids g c a) (u : Equiv.Perm (Vert m)) (he : simple h = reindex u (simple g)) :
    Avoids h c a := by
  intro D hs hd hsum
  let E := fun i j x y => D i j (u.symm x) (u.symm y)
  have hr (x y) : edge h x y = edge g (u x) (u y) := by
    rw [Bool.eq_iff_iff, ← simple_adj, ← simple_adj, he]
    rfl
  have hp (i j x y) (hxy : E i j x y) (hb : x ≠ y ∧ edge g x y = c) : False := by
    apply hd _ _ _ _ hxy
    exact ⟨fun h' => hb.1 (u.symm.injective h'), by simpa only [hr,Equiv.apply_symm_apply] using hb.2⟩
  have hm (i j) : (𝔼 x, 𝔼 y, flag (E i j x y)) = 𝔼 x, 𝔼 y, flag (D i j x y) := by
    apply Fintype.expect_equiv u.symm
    intro x
    exact Fintype.expect_equiv u.symm _ _ (fun _ => rfl)
  obtain ⟨f,hf⟩ := ha E (fun _ _ _ _ => hs _ _ _ _) hp (by simp_rw [hm]; exact hsum)
  exact ⟨fun i => u.symm (f i), hf⟩

end Ramsey.Mass

module
public import Ramsey.Resilience
public import Ramsey.DepthUpper
public import Ramsey.WideNumbers

@[expose] public section

/-! # Joint statement including existence of refutations and growing bottom fan-in

All labelings of the same undirected graph satisfy all the bounds.
The given representation by a directed matrix can also be chosen freely.
-/
noncomputable section
open scoped BigOperators Classical
open Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024

variable {m : ℕ}

/-- The original parity DAG and affine bounds, the degree sandwich,
and size bounds for all semantic sums of products over F₂. -/
def MainEvent (G : SimpleGraph (Vertex m)) : Prop :=
  CompleteBounds G ∧
  ∀ g : RG m, simple g = G →
    (∀ (F : Type) [Field F], PC (ramseyInputs (Positions m) F g) (3*m*m+1) 1) ∧
    ∀ w : ℕ, 1 ≤ w →
      (∃ n, n + 1 = 3*2^(3*m*m+1) ∧
        Nonempty (Parity.DepthFour (Parity.leaf (Positions m) g) w n n)) ∧
      ∀ s n, Parity.DepthFour (Parity.leaf (Positions m) g) w s n →
        (w ≤ m → Real.exp ((m:ℝ)^2 / ((w:ℝ) * 2^(72+77*w))) ≤ 4*(s:ℝ)) ∧
        (2^(156*w) ≤ m → Real.exp ((m:ℝ)*Real.sqrt m / 2^72) ≤ 4*(s:ℝ))

theorem joint (hm : 2^73 ≤ m) :
    (𝔼 G : SimpleGraph (Vertex m), flag (¬ ∀ u : Equiv.Perm (Vertex m),
      MainEvent (reindex u G))) ≤ 2*(1/2:ℝ)^m := by
  apply le_trans _ (simultaneous_wide (show 2^23 ≤ m by omega))
  refine Finset.expect_le_expect fun G _ => flag_mono ?_
  intro h hn
  apply h
  intro u
  obtain ⟨hG,hW⟩ := hn u
  refine ⟨hG,?_⟩
  intro g he
  have hu : Unsat (simple g) := he.symm ▸ hG.1.1
  refine ⟨fun F _ => hu.pc_complete F g,?_⟩
  intro w hw
  refine ⟨hu.depth_complete g hw,?_⟩
  intro s n π
  exact ⟨fun hwm => (hW g he).explicit hm hw hwm π,
    fun hwm => (hW g he).growing hm hw hwm π⟩

end BinaryRamsey

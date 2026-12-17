module
public import Ramsey.CoreMix.Repair

/-! # Making the repair symmetric and checking the three possible cell values -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Forbidden Opposite blocked bucketCost)
variable {n k q : ℕ} {a : ℝ} {V : Type} {G : BitsGraph V} {c : Bool}
  {R : Forbidden k V} {e : Fin k → Fin q → V} {b : Budget}
  {X : Type} [Fintype X] {W : X → X → ℝ}
  {i j : Fin k} {u v : Fin q} {r : ℝ}

variable {M : Forbidden k (Fin q)}

structure Repaired (b : Budget) (R : Forbidden k V) (e : Fin k → Fin q → V)
    (M : Forbidden k (Fin q)) : Prop where
  disjoint : ∀ i j u v, M i j u v → ¬ blocked R e i j u v
  diag : ∀ i u v, ¬ M i i u v
  symm : ∀ i j u v, M i j u v ↔ M j i v u
  cuts : ∀ i j, i ≠ j → Works b (weight (blocked R e i j) (M i j))

theorem repair (hr : CutRoom b n a) (he : Injective (uncurry e))
    (hG : Weighted G c n a) (hR : Opposite (edge G) c R) :
    ∃ M, Repaired b R e M := by
  have hp (i j : Fin k) (h : i < j) := patch hr he hG hR h
  choose! m hm using hp
  let M : Forbidden k (Fin q) := fun i j u v =>
    (i < j ∧ m i j u v) ∨ (j < i ∧ m j i v u)
  refine ⟨M,?_,fun _ _ _ => by simp [M],fun _ _ _ _ => or_comm,?_⟩
  · intro i j u v h hn
    rcases h with h|h
    · exact (hm i j h.1).1 u v h.2 hn
    exact (hm j i h.1).1 v u h.2 ((block_symm R e i j u v).mp hn)
  intro i j h
  rcases lt_or_gt_of_ne h with hij|hji
  · have hy : M i j = m i j := by funext u v; simp [M,hij,hij.not_gt]
    rw [hy]; exact (hm i j hij).2.1
  have hw : weight (blocked R e i j) (M i j) =
      fun u v => weight (blocked R e j i) (m j i) v u := by
    funext u v
    simp only [weight,block_symm R e i j,M,hji,hji.not_gt]
    simp
  rw [hw]; exact (hm j i hji).2.2

def template (R : Forbidden k V) (e : Fin k → Fin q → V)
    (M : Forbidden k (Fin q)) : Table (Fin k) (Fin q) :=
  fun i j u v => flag (blocked R e i j u v) + flag (M i j u v)

theorem Repaired.template (h : Repaired b R e M) : Template (template R e M) := by
  constructor
  · intro i j u v
    simp only [CoreMix.template,block_symm R e i j,h.symm i j]
  · intro i j u v
    unfold CoreMix.template flag
    split_ifs <;> norm_num
  intro i j u v
  by_cases hM : M i j u v
  · simp [CoreMix.template,flag,hM,h.disjoint i j u v hM]
  by_cases hh : blocked R e i j u v <;> norm_num [CoreMix.template,flag,hM,hh]

theorem Repaired.cell (h : Repaired b R e M) (i j : Fin k) (u v : Fin q) :
    let w := weight (blocked R e i j) (M i j) u v
    let m := flag (M i j u v)
    (w = 0 ∧ m = 0) ∨ (w = 1 ∧ m = 0) ∨ (w = 2 ∧ m = 1) := by
  by_cases hM : M i j u v
  · norm_num [weight,flag,hM,h.disjoint i j u v hM]
  by_cases hr : blocked R e i j u v <;> norm_num [weight,flag,hM,hr]

end Ramsey.CoreMix

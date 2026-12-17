module
public import Ramsey.CoreMix.BalanceGoal

/-! # One symmetric repair serving both cut scales -/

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

def Works (b : Budget) (W : X → X → ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ b.all.atom → Cut W t b.η b.D

theorem works (h : CutRoom b n a) (hw : BothCuts W ((n:ℝ)^a) ((n:ℝ)^(-a/8)+1/(n:ℝ)^a)) :
    Works b W ∧ Works b (fun u v => W v u) := by
  have he {W : X → X → ℝ} {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ b.all.atom)
      (h₁ : Cut W t ((n:ℝ)^(-a/8)+1/(n:ℝ)^a+2*(n:ℝ)^a*t) (2*(n:ℝ)^a)) :
      Cut W t b.η b.D := by
    have hy := (add_le_add_right
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(n:ℝ)^a))
      ((n:ℝ)^(-a/8)+1/(n:ℝ)^a)).trans h.deviation
    intro p hp f hf
    obtain ⟨hx,hz⟩ := h₁ p hp f hf
    refine ⟨le_trans ?_ (hx.trans h.height),fun q hq =>
      (hz _ hq).trans (add_le_add hy (mul_le_mul_of_nonneg_right h.height ht))⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt hy (mem_filter.mp hx).2⟩
  exact ⟨fun t ht hs => he ht hs (hw t ht).1,fun t ht hs => he ht hs (hw t ht).2⟩

theorem neutral (hη : 0 ≤ b.η) (hd : 0 ≤ b.D) :
    Works b (fun _ _ : X => 1) := by
  intro t ht _ p hp f hf
  simp [deviation,hη.not_gt,hd]
  intros
  positivity

theorem block_symm (R : Forbidden k V) (e : Fin k → Fin q → V)
    (i j : Fin k) (u v : Fin q) : blocked R e i j u v ↔ blocked R e j i v u := or_comm

theorem block_diag (R : Forbidden k V) (e : Fin k → Fin q → V)
    (i : Fin k) (u v : Fin q) : ¬ blocked R e i i u v := by simp [blocked]

def Both (b : Budget) (R M : Fin q → Fin q → Prop) :=
  (∀ u v, M u v → ¬ R u v) ∧ Works b (weight R M) ∧ Works b (fun u v => weight R M v u)

theorem patch (hr : CutRoom b n a) (he : Injective (uncurry e))
    (hG : Weighted G c n a) (hR : Opposite (edge G) c R)
    (hij : i < j) : ∃ M, Both b (blocked R e i j) M := by
  let bkt : Fin k → Fin q ↪ V := fun l =>
    ⟨e l,fun u v hu => congrArg Prod.snd (he (a₁:=(l,u)) (a₂:=(l,v)) hu)⟩
  have hr' (u v : Fin q) (h : blocked R e i j u v) :
      bkt i u = bkt j v ∨ edge G (bkt i u) (bkt j v) ≠ c := by
    rcases eq_or_ne (e i u) (e j v) with h₀|h₀
    · exact Or.inl h₀
    exact Or.inr (hR i j hij _ _ h₀ ((h.resolve_right (fun a => hij.not_gt a.1)).2))
  obtain ⟨M,hm,hb⟩ := hG (Fin q) (bkt i) (bkt j) _ hr'
  refine ⟨M,?_,works hr (hb a le_rfl)⟩
  intro u v hM h
  exact (hr' u v h).elim (hm u v hM).1 (fun hn => hn (hm u v hM).2)

end Ramsey.CoreMix

module
public import Ramsey.CoreMix.Symmetric

/-! # Changing all the reserved pairs to weight one -/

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

variable {H : Type} {g : Fin k → H} {E : H → H → Prop}

def eraseWeight (R : Forbidden k V) (e : Fin k → Fin q → V) (M : Forbidden k (Fin q))
    (g : Fin k → H) (E : H → H → Prop) : Table (Fin k) (Fin q) :=
  fun i j => if E (g i) (g j) then fun _ _ => 1 else weight (blocked R e i j) (M i j)

def eraseBonus (M : Forbidden k (Fin q)) (g : Fin k → H) (E : H → H → Prop) :
    Table (Fin k) (Fin q) :=
  fun i j u v => if E (g i) (g j) then 0 else flag (M i j u v)

theorem Repaired.integral (h : Repaired b R e M) (g : Fin k → H)
    (hs : ∀ a b, E a b ↔ E b a) :
    Integral (eraseWeight R e M g E) (eraseBonus M g E) := by
  have h₁ (i j : Fin k) (u v : Fin q) :
      0 ≤ eraseWeight R e M g E i j u v ∧ eraseWeight R e M g E i j u v ≤ 2 := by
    by_cases hx : E (g i) (g j)
    · norm_num [eraseWeight,hx]
    simp only [eraseWeight,ite_eq_right hx]
    rcases h.cell i j u v with c|c|c <;> norm_num [c.1]
  refine ⟨⟨?_,?_,fun _ _ _ _ => (h₁ _ _ _ _).1,fun _ _ _ _ => (h₁ _ _ _ _).2⟩,?_,?_⟩
  · intro i u v
    by_cases hx : E (g i) (g i)
    · simp [eraseWeight,hx]
    simp [eraseWeight,hx,weight,h.diag,block_diag,flag]
  · intro i j u v
    by_cases hx : E (g i) (g j)
    · simp [eraseWeight,hx,(hs _ _).mp hx]
    simp [eraseWeight,hx,mt (hs _ _).mpr hx,weight,h.symm i j,block_symm R e i j]
  · intro i j u v
    by_cases hx : E (g i) (g j)
    · simp [eraseBonus,hx,(hs _ _).mp hx]
    simp [eraseBonus,hx,mt (hs _ _).mpr hx,h.symm i j]
  intro i j u v
  by_cases hx : E (g i) (g j)
  · simp [eraseWeight,eraseBonus,hx]
  simpa only [eraseWeight,eraseBonus,ite_eq_right hx] using h.cell i j u v

theorem Repaired.masked (h : Repaired b R e M) (d : b.Valid k) :
    Masked b R e (CoreMix.template R e M) := by
  refine ⟨h.template,?_⟩
  intro H g E _ hs
  let T := eraseWeight R e M g E
  have hc (i j : Fin k) (hne : i ≠ j) : Works b (T i j) := by
    by_cases hx : E (g i) (g j)
    · simp only [T,eraseWeight,ite_eq_left hx]
      exact neutral d.cuts.1 d.cuts.2
    simpa only [T,eraseWeight,ite_eq_right hx] using h.cuts i j hne
  refine ⟨T,eraseBonus M g E,h.integral g hs,?_,
    fun i j hne => hc i j hne _ d.short.1 d.ordered,
    fun i j hne => hc i j hne _ d.long.1 le_rfl,?_⟩
  · intro i j u v
    by_cases hx : E (g i) (g j)
    · simp [T,eraseWeight,eraseBonus,CoreFlow.mark,reserved,flag,hx]
    by_cases hM : M i j u v
    · norm_num [T,eraseWeight,eraseBonus,CoreFlow.mark,reserved,flag,hx,CoreMix.template,weight,hM,
        h.disjoint i j u v hM]
    by_cases hr : blocked R e i j u v <;>
      norm_num [T,eraseWeight,eraseBonus,CoreFlow.mark,reserved,flag,hx,CoreMix.template,weight,hM,hr]
  intro i j hij hF u v hl hr
  have hk : blocked R e i j u v := Or.inl ⟨hij,hr⟩
  have hn : ¬ E (g i) (g j) := by intro hy; norm_num [reserved,flag,hy] at hF
  have hm : ¬ M i j u v := fun hu => h.disjoint _ _ _ _ hu hk
  exact hl (by norm_num [T,eraseWeight,hn,weight,flag,hk,hm])

end Ramsey.CoreMix

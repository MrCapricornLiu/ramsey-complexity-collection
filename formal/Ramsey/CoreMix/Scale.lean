module
public import Ramsey.CoreMix.Goal
public import Ramsey.CoreFlow.Normal

/-! # Transfer a partial law to a coarser test scale -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix
open ReserveJanson (Distribution)
open CoreLocal

variable {I V : Type} [Fintype I] [Fintype V]

variable {W B U : Table I V} {p : I → V → ℝ}
  {J P F : I → I → ℝ} {x z : I → V} {w : (I → V) → ℝ} {π : I → ℕ}
  {S : Finset I} {i : I} {m a k C D η Z : ℝ} {s : ℕ}
local notation "n" => Fintype.card I

variable {b : Budget} {t : Test} {R Y : ℝ}

omit [Fintype I] in
theorem relax {q : V → ℝ} (hp : Dist q k) (h : k ≤ a) : Dist q a :=
  ⟨hp.mass,hp.nonneg,fun x => (hp.atom x).trans h⟩

omit [Fintype I] in
theorem relax_flow (h : Flow W k Z S x p w) (hk : k ≤ a) :
    Flow W a Z S x p w := by
  induction h with
  | done => exact Flow.done _ _
  | step hi hp s q g dom _ ih =>
    exact Flow.step hi (fun _ hj => relax (hp _ hj) hk) s q g dom ih

theorem Test.lower {H : ℝ} (ht : t.Valid H) (hη : 0 ≤ η) (h : ℕ) :
    1 ≤ t.limit h η :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ht.2.1
    (one_le_pow₀ (by linarith))) (one_le_pow₀ (by norm_num))

omit [Fintype I] [Fintype V] in
theorem live_values (h : Integral W B) (i j : I) (u v : V) :
    W i j u v = 0 ∨ 1 ≤ W i j u v := by
  rcases h.cell i j u v with a|a|a <;> norm_num [a.1]

def spill (t : Test) (W : Table I V) (p : I → V → ℝ) (η : ℝ)
    (L : Finset (I × Finset I)) (z : I → V) :=
  ∃ a ∈ L, ¬ Normal p W t.cutoff (t.limit n η) z a.2 a.1

theorem estimate {H : ℝ} (hW : Integral W B) (ht : t.Valid H)
    (hη : 0 ≤ η) (hd : 0 ≤ D) (hc : CutAll W t.atom η D)
    (h : Flow W k Z univ x p w) (hp : ∀ i, Dist (p i) H)
    (hk : k ≤ t.atom) (L : Finset (I × Finset I))
    (hL : ∀ a ∈ L, a.1 ∉ a.2) (hsize : (L.card:ℝ) ≤ Y) :
    event w (spill t W p η L) ≤ t.failure n D Y := by
  have ht0 := ht.1
  have hw := relax_flow h hk
  apply le_trans (CoreFlow.tail I V W _ Z _ _ hW.wt (live_values hW)
    ht0 hη hd hc x p w hw t.cutoff t.height t.exceptions ht.2.1
    (fun i => hw.atom i (mem_univ _)) (fun j v => ?_) L hL)
  · exact mul_le_mul_of_nonneg_right hsize (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hp j).atom v) (by norm_num)) (by positivity)) ht.2.2

end Ramsey.CoreMix

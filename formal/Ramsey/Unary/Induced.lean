module
public import Ramsey.Unary.Restrict
public import Ramsey.Unary.Blocks

/-! # Law on a fixed induced subgraph -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open Function Restriction

private def mass (p : ℝ) (b : Bool) := if b then p else 1-p

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
private lemma fibre (p : ℝ) (f : I → J) (hf : Injective f) (b : I → Bool) :
    (∑ g : J → Bool, if g ∘ f = b then ∏ j, mass p (g j) else 0) =
    ∏ i, mass p (b i) := by
  let m (j : J) (x : Bool) := if ∀ i, f i = j → x = b i then mass p x else 0
  trans ∑ g : J → Bool, ∏ j, m j (g j)
  · refine sum_congr rfl fun g _ => ?_
    split
    · rename_i h
      refine prod_congr rfl fun j _ => ?_
      exact (ite_eq_left (by
        intro i he
        exact he ▸ congrFun h i) : m j (g j) = _).symm
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ (f i)) (show m (f i) (g (f i)) = 0 from
        ite_eq_right fun ht => hi (ht i rfl))).symm
  rw [← Fintype.prod_sum (κ := fun _ : J => Bool) m]
  symm
  apply Fintype.prod_of_injective f hf
  · intro j hj
    have hn (i) : f i ≠ j := fun h => hj ⟨i,h⟩
    simp [m,hn,mass]
  · intro i
    rw [Fintype.sum_eq_single (b i)]
    · exact (ite_eq_left fun j hj => by rw [hf hj] : m (f i) (b i) = _).symm
    exact fun j hj => ite_eq_right fun hh => hj (hh i rfl)

private lemma project (p : ℝ) (f : I → J) (hf : Injective f)
    (F : (I → Bool) → ℝ) :
    (∑ g : J → Bool, (∏ j, mass p (g j))*F (g ∘ f)) =
    ∑ b, (∏ i, mass p (b i))*F b := by
  simp_rw [← fibre p f hf, sum_mul]
  rw [sum_comm (s:= (univ : Finset (I → Bool)))]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_eq_single (g ∘ f)]
  · simp
  exact fun b hb => by simp [Ne.symm hb]

variable {V : Type} [Fintype V] [LinearOrder V]

lemma induced {U : Type} [Fintype U] [LinearOrder U]
    (f : U → V) (hs : StrictMono f) (p : ℝ) (E : (U → U → Prop) → Prop) :
    probability (V:=V) p (fun R => E (toSet f R)) = probability p E := by
  have hf : Injective f := hs.injective
  let e := Prod.map f f
  let F (g : U × U → Bool) := flag (E (rand (fun b => b = true) g))
  refine Eq.trans ?_ (project p e (hf.prodMap hf) F)
  unfold probability
  refine sum_congr rfl fun g _ => ?_
  have ht : toSet f (rand (fun b => b = true) g) =
      rand (fun b => b = true) (g ∘ e) := by
    ext x y
    have hm := hs.monotone
    change (f x ≠ f y ∧ g (min (f x) (f y), max (f x) (f y)) = true) ↔
      (x ≠ y ∧ g (f (min x y),f (max x y)) = true)
    rw [hm.map_min,hm.map_max,hf.ne_iff]
  exact congrArg (fun R => (∏ j, mass p (g j))*flag (E R)) ht

end Ramsey.Unary

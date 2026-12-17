module
public import Ramsey.CellTree.Goal

/-! # Separation and interpolation for low-degree queries -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellTree

open Parity Local Tree MvPolynomial

variable {σ τ ξ Z Y : Type} {d a b : ℕ}

lemma all_of_card [Fintype σ] (f : Func σ) (h : Fintype.card σ ≤ d) :
    f ∈ V σ d := by
  have he : f = ∑ x, f x • (Pi.single x 1 : Func σ) := by
    funext z
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  rw [point_expansion]
  exact Submodule.sum_mem _ fun u _ =>
    Submodule.smul_mem _ _ (bitMon_V ((card_le_univ u).trans h))

lemma pull (p : σ → τ) {f : Func σ} (hf : f ∈ V σ d) :
    (fun x => f (x ∘ p)) ∈ V τ d := by
  obtain ⟨Q,hQ,rfl⟩ := V_rep hf
  have hu : (fun x => booleanEval Q (x ∘ p)) = booleanEval (rename p Q) := by
    funext
    simp [booleanEval,eval_rename,Function.comp_def]
  rw [hu]
  exact booleanEval_mem_rm _ ((totalDegree_rename_le _ _).trans hQ)

lemma one_test [Fintype σ] (p : σ → τ) (h : Fintype.card σ ≤ d) (f : Bits σ → Prop) :
    Queryable d (fun x => f (x ∘ p)) := by
  let g := fun x => if f x then (1:K) else 0
  obtain ⟨Q,hQ,he⟩ := V_rep (pull p (all_of_card g h))
  refine ⟨Q,hQ,?_⟩
  rw [he]
  simp [g]

def Interpolates (d : ℕ) (c : Bits σ → Z) : Prop :=
  ∀ x, ∃ f ∈ V σ d, ∀ y, c y = c x → f y = if y = x then 1 else 0

def both (p : τ → σ) (q : ξ → σ) (c : Bits τ → Z) (e : Bits ξ → Y)
    (x : Bits σ) : Z × Y := (c (x ∘ p),e (x ∘ q))

lemma combine {p : τ → σ} {q : ξ → σ} {c : Bits τ → Z} {e : Bits ξ → Y}
    (hpq : ∀ y x : Bits σ, y ∘ p = x ∘ p → y ∘ q = x ∘ q → y = x)
    (hc : Interpolates a c) (he : Interpolates b e) :
    Interpolates (a+b) (both p q c e) := by
  intro x
  obtain ⟨f,hf,hu⟩ := hc (x ∘ p)
  obtain ⟨g,hg,hv⟩ := he (x ∘ q)
  refine ⟨_,mul_V (pull p hf) (pull q hg),fun y hy => ?_⟩
  rw [Pi.mul_apply,hu _ (congrArg Prod.fst hy),hv _ (congrArg Prod.snd hy)]
  by_cases h : y ∘ p = x ∘ p
  · by_cases h' : y ∘ q = x ∘ q
    · simp [hpq y x h h']
    · simp [h',show y ≠ x from fun hh => h' (by rw [hh])]
  · simp [h,show y ≠ x from fun hh => h (by rw [hh])]

lemma both_sep [Fintype τ] [Fintype ξ] (p : τ → σ) (q : ξ → σ)
    (c : Bits τ → Z) (e : Bits ξ → Y) (ha : Fintype.card τ ≤ d) (hb : Fintype.card ξ ≤ d) :
    Separates (both p q c e) d := by
  intro x y hxy
  by_cases h : x.1 = y.1
  · have h' : x.2 ≠ y.2 := fun he => hxy (Prod.ext h he)
    exact ⟨fun z => z.2 = x.2,rfl,Ne.symm h',one_test q hb fun x' => e x' = x.2⟩
  · exact ⟨fun z => z.1 = x.1,rfl,Ne.symm h,one_test p ha fun x' => c x' = x.1⟩

end Ramsey.CellTree

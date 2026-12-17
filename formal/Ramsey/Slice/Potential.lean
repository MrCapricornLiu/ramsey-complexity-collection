module
public import Ramsey.Slice.Challenge
public import Ramsey.Critical.Repeat

/-! # Pair contributions of strict inputs on the clique branch -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Submodule
namespace Ramsey.Slice
open Parity (K Func)
open Critical (chooseBranch failure)

variable {m : ℕ} {g : RG m} {P : Type} [Fintype P]

abbrev Coeff (P V : Type) := P → P → V → V → K

def Legal (g : RG m) (c : Coeff P (Vert m)) : Prop :=
  ∀ i j u v, i = j ∨ edge g u v = true → c i j u v = 0

def total (c : Coeff P (Vert m)) (x : P → Vert m) :=
  ∑ i, ∑ j, c i j (x i) (x j)

def Pairwise (g : RG m) (f : Func (Variable m)) :=
  ∃ c : Coeff (Positions m) (Vert m), Legal g c ∧
    ∀ x, f (chooseBranch true x) = total c x

theorem atom (g : RG m) (t : ClauseIndex m) :
    Pairwise g (failure (Core.signed g t)) := by
  let i := t.1.val.1
  let j := t.1.val.2
  let a := t.2.1
  let b := t.2.2
  let w (u v : Vert m) : K :=
    if u=a ∧ v=b ∧ (a=b ∨ edge g a b ≠ true) then 1 else 0
  let c (p q : Positions m) (u v : Vert m) := if p=i then (if q=j then w u v else 0) else 0
  refine ⟨c,?_,?_⟩
  · intro p q u v h
    by_cases hp : p = i
    · by_cases hq : q = j
      · subst p q
        have e := h.resolve_left t.1.property.ne
        simp only [c,ite_true,w]
        apply ite_eq_right
        rintro ⟨rfl,rfl,he⟩
        rcases he with he | hne
        · simp [edge,he] at e
        exact hne e
      simp [c,hq]
    simp [c,hp]
  intro x
  rw [Critical.failure,Core.signed_eq,booleanEval_ramseyInput]
  change w (x i) (x j) = _
  simp [total,c]

theorem pairs {f : Func (Variable m)} (hf : f ∈ span K (Core.inputs (Core.signed g))) :
    Pairwise g f := by
  refine Submodule.span_induction (p:=fun f _ => Pairwise g f) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨t,rfl⟩
    exact atom g t
  · exact ⟨0,fun _ _ _ _ _ => rfl,by simp [total]⟩
  · rintro f h _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a+b,fun i j u v e => by simp [ha i j u v e,hb i j u v e],
      fun x => by simp [ea x,eb x,total,sum_add_distrib]⟩
  rintro k f _ ⟨a,ha,ea⟩
  exact ⟨k • a,fun i j u v e => by simp [ha i j u v e],fun x => by simp [ea x,total,mul_sum]⟩

/-- Relabel the positions and extract all the tests at once. -/
theorem certify {T : Finset (Func (Variable m))} (e : P ≃ Positions m)
    (ht : Critical.Tests T (span K (Core.inputs (Core.signed g)))) :
    ∃ c : T → Coeff P (Vert m), (∀ a, Legal g (c a)) ∧
      ∀ x, ∃ a, total (c a) x ≠ 0 := by
  have h (i : T) := pairs (ht.1 i.val i.property)
  unfold Pairwise at h
  choose b hb he using h
  refine ⟨fun a i j => b a (e i) (e j),?_,?_⟩
  · exact fun a i j u v h => hb _ _ _ _ _ (h.imp_left (congrArg e))
  intro x
  obtain ⟨f,hf,hx⟩ := ht.2 (chooseBranch true (x ∘ e.symm))
  let a : T := ⟨f,hf⟩
  refine ⟨a,?_⟩
  change a.val _ ≠ _ at hx
  rw [he a,total,← e.sum_comp] at hx
  simp_rw [← e.sum_comp (fun j => b a _ j _ _)] at hx
  simpa [total] using hx

end Ramsey.Slice

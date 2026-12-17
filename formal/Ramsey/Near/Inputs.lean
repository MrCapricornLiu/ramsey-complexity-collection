module
public import Ramsey.Near.Interpolate

/-! # The original clause indices and their block representation -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset Module Submodule
namespace Ramsey.Near
open Parity (K V Func)
open Local Search

variable {m d : ℕ} {g : RG m} {b : Point m → K}

abbrev Idx (m : ℕ) := Pairs m × Point m

def pack (m : ℕ) : Idx m ≃ ClauseIndex m where
  toFun t := (t.1,left t.2,right t.2)
  invFun t := (t.1,Sum.elim t.2.1 t.2.2)
  left_inv t := by
    refine Prod.ext rfl ?_
    funext w
    cases w <;> rfl
  right_inv _ := rfl

def atom (g : RG m) (t : Idx m) := Critical.failure (Core.signed g (pack m t))

def Hit (g : RG m) (t : Idx m) (x : Assignment m) :=
  readPair t.1 x = t.2 ∧ Bad g (x none) t.2

theorem eval_atom (g : RG m) (t : Idx m) (x : Assignment m) :
    atom g t x = if Hit g t x then 1 else 0 := by
  rw [atom,Critical.failure,Core.signed_eq,booleanEval_ramseyInput]
  refine if_congr ?_ rfl rfl
  change left (readPair t.1 x) = left t.2 ∧ right (readPair t.1 x) = right t.2 ∧
    Bad g (x none) t.2 ↔ Hit g t x
  constructor
  · rintro ⟨hl,hr,hb⟩
    refine ⟨?_,hb⟩
    funext w
    cases w with
    | inl i => exact congrFun hl i
    | inr i => exact congrFun hr i
  exact fun h => ⟨congrArg left h.1,congrArg right h.1,h.2⟩

theorem sum_atom (g : RG m) (i : Pairs m) (b : Point m → K) :
    test g i b = ∑ w, b w • atom g (i,w) := by
  funext x
  rw [Finset.sum_apply,Fintype.sum_eq_single (readPair i x)]
  · by_cases e : Bad g (x none) (readPair i x) <;> simp [test,eval_atom,Hit,e]
  intro y hy
  simp [eval_atom,Hit,Ne.symm hy]

theorem in_span {i : Pairs m} {A : Finset (Idx m)}
    (hb : ∀ w, b w ≠ 0 → (i,w) ∈ A) :
    test g i b ∈ span K (↑(A.image (atom g)) : Set (Func (Variable m))) := by
  rw [sum_atom]
  refine Submodule.sum_mem _ fun w _ => ?_
  by_cases hw : b w = 0
  · rw [hw,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (subset_span (mem_image_of_mem _ (hb w hw)))

/-- The corrected tests are full unions of disjoint original violations. -/
theorem test_iff (g : RG m) (i : Pairs m) (b : Point m → K) (x : Assignment m) :
    test g i b x ≠ 0 ↔ b (readPair i x) ≠ 0 ∧ Bad g (x none) (readPair i x) := by
  by_cases e : Bad g (x none) (readPair i x) <;> simp [test,e]

def Covers (g : RG m) (U : Finset (Idx m)) : Prop :=
  ∀ x, ∃ t ∈ U, Hit g t x

theorem of_core {u : ℕ} (h : u ∈ Core.coreSizes (Core.signed g)) :
    ∃ U : Finset (Idx m), U.card = u ∧ Covers g U := by
  obtain ⟨D,rfl,hD⟩ := h
  push Not at hD
  refine ⟨D.map (pack m).symm.toEmbedding,card_map _, ?_⟩
  intro x
  obtain ⟨t,ht,he⟩ := hD x
  have hx : atom g ((pack m).symm t) x ≠ 0 := by
    rw [atom,Equiv.apply_symm_apply]
    exact (Critical.failure_iff _ _).mpr he
  rw [eval_atom] at hx
  exact ⟨_,mem_map.mpr ⟨t,ht,rfl⟩,of_not_not (fun hn => hx (ite_eq_right hn))⟩

/-- Each original label has a test supported inside A on that same pair. -/
def Repairs (g : RG m) (d : ℕ) (U A : Finset (Idx m)) : Prop :=
  ∀ t ∈ U, ∃ b : Point m → K, b t.2 = 1 ∧
    (∀ w, b w ≠ 0 → (t.1,w) ∈ A) ∧ test g t.1 b ∈ V (Variable m) d

end Ramsey.Near

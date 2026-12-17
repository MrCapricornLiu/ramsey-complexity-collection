module
public import Ramsey.Core.Actual
public import Ramsey.Core.Minimum

@[expose] public section

/-! # One common signed CNF for several presentations of the Ramsey inputs -/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Finset
namespace Ramsey.Core

open StrictResPC (literal indicator indicator_one)

variable {m : ℕ} (g : RG m)

def bits (i : Positions m) (x : Vert m) : Finset (Variable m × Bool) :=
  univ.image fun b => (some (i,b),!(x b))

def body (t : ClauseIndex m) :=
  bits t.1.val.1 t.2.1 ∪ bits t.1.val.2 t.2.2

def signed (t : ClauseIndex m) : Finset (Variable m × Bool) :=
  if t.2.1 = t.2.2 then body t else insert (none,edge g t.2.1 t.2.2) (body t)

theorem signed_width (t : ClauseIndex m) :
    ((signed g t).filter fun l => l.1 ≠ none).card ≤ 2*m := by
  have hs : (signed g t).filter (fun l => l.1 ≠ none) ⊆ body t := by
    intro l hl
    obtain ⟨hl,h⟩ := mem_filter.mp hl
    unfold signed at hl
    split at hl
    · exact hl
    exact (mem_insert.mp hl).resolve_left fun he => h (congrArg Prod.fst he)
  have hc (i : Positions m) (x : Vert m) : (bits i x).card ≤ m :=
    card_image_le.trans (by simp)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (hc _ _) (hc _ _)))

variable (F : Type) [Field F]

private theorem bits_eq (i : Positions m) (x : Vert m) :
    indicator F (bits i x) = labelTest i x := by
  rw [indicator,bits,prod_image]
  · apply prod_congr rfl
    intro j _
    cases x j <;> simp [literal]
  intro a _ b _ h
  exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj h).1)).2

theorem signed_eq (t : ClauseIndex m) :
    indicator F (signed g t) =
      ramseyInput g t.1.val.1 t.1.val.2 t.2.1 t.2.2 := by
  have hdis : Disjoint (bits t.1.val.1 t.2.1) (bits t.1.val.2 t.2.2) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨b,_,he⟩ := mem_image.mp hz'
    exact t.1.property.ne (Prod.mk.inj (Option.some.inj (Prod.mk.inj he).1)).1.symm
  have hb : indicator F (body t) = labelTest t.1.val.1 t.2.1 * labelTest t.1.val.2 t.2.2 := by
    rw [← bits_eq F,← bits_eq F,body,indicator,prod_union hdis]
    rfl
  rw [ramseyInput,← hb,signed,selector]
  split
  · simp
  have hn : (none,edge g t.2.1 t.2.2) ∉ body t := by simp [body,bits]
  rw [indicator,prod_insert hn,mul_comm]
  rfl

theorem range_eq :
    Set.range (indicator F ∘ signed g) = ramseyInputs (Positions m) F g := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,_,t.1.property.ne,_,_,signed_eq g F t⟩
  rintro ⟨i,j,h,x,y,rfl⟩
  rcases lt_or_gt_of_ne h with h'|h'
  · exact ⟨(⟨(i,j),h'⟩,x,y),signed_eq g F _⟩
  refine ⟨(⟨(j,i),h'⟩,y,x),(signed_eq g F _).trans ?_⟩
  change ramseyInput g j i y x = ramseyInput g i j x y
  rw [ramseyInput,ramseyInput,mul_comm (labelTest j y)]
  have hxy : edge g y x = edge g x y := Bool.xor_comm _ _
  rw [selector,selector,hxy,eq_comm (a:=y) (b:=x)]

theorem signed_clause (t : ClauseIndex m) (a : Assignment m) :
    (∃ l ∈ signed g t, a l.1 = l.2) ↔
      Sat a (BinaryRamsey.clause (simple g) t.1.val.1 t.1.val.2 t.2.1 t.2.2) := by
  apply not_iff_not.mp
  push Not
  rw [← indicator_one (ZMod 2),signed_eq,booleanEval_ramseyInput,sat_clause]
  split <;> simp_all

theorem signed_unsat (hu : Unsat (simple g)) :
    ¬ ∃ a : Assignment m, ∀ t, ∃ l ∈ signed g t, a l.1 = l.2 := by
  rintro ⟨a,h⟩
  apply hu
  refine ⟨a,?_⟩
  rintro C ⟨i,j,hij,x,y,rfl⟩
  exact (signed_clause g (⟨(i,j),hij⟩,x,y) a).mp (h _)

theorem inputs_eq :
    Parity.SupportedBy (inputs (signed g)) = Parity.leaf (Positions m) g := by
  rw [← supported_ramsey,← range_eq,← Set.range_comp]
  rfl

end Ramsey.Core

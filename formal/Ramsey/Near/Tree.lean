module
public import Ramsey.Near.Inputs

/-! # Searching by corrected tests

A negative answer discards all still live labels in that test. A positive
answer identifies a live label by bit queries. The same original input is
violated throughout the leaf, even when the selector is still unknown.
-/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset
namespace Ramsey.Near
open Parity (K V Func)
open Local Search

variable {m d : ℕ} {g : RG m} {U A L : Finset (Idx m)}

/-- L consists of the labels that have not yet been ruled out. -/
theorem search (hd : 1 ≤ d) (hu : Covers g U) (hr : Repairs g d U A)
    (S : Set (Assignment m)) (hl : ∀ x ∈ S, ∀ t ∈ A, Hit g t x → t ∈ L) :
    Tree (Search.axioms g) d S L.card := by
  induction L using Finset.strongInductionOn generalizing S with
  | _ L ih =>
    by_cases hs : S.Nonempty
    case neg => exact Tree.empty hs
    obtain ⟨x,hx⟩ := hs
    obtain ⟨t,ht,he⟩ := hu x
    obtain ⟨b,hb,ha,hv⟩ := hr t ht
    let C (s : Idx m) := s.1 = t.1 ∧ b s.2 ≠ 0
    let D := L.filter (fun s => ¬C s)
    let R := L.filter C
    have hc : C t := ⟨rfl,hb.trans_ne one_ne_zero⟩
    have ht' : t ∈ L := hl x hx t (ha _ hc.2) he
    have hlt : D ⊂ L := ⟨filter_subset _ _,fun h => (mem_filter.mp (h ht')).2 hc⟩
    have e : D.card + R.card = L.card := by
      rw [Nat.add_comm]; exact card_filter_add_card_filter_not C
    have hq : Tree.Queryable d (fun x => test g t.1 b x ≠ 0) := by
      obtain ⟨P,hP,he⟩ := Parity.V_rep hv
      exact ⟨P,hP,by rw [he]; simp⟩
    rw [← e]
    apply Tree.split_on _ hq
    · apply ih D hlt
      intro y hy s hs he
      refine mem_filter.mpr ⟨hl _ hy.1 _ hs he,?_⟩
      rintro ⟨ei,hn⟩
      apply hy.2
      rw [test_iff,← ei,he.1]
      exact ⟨hn,he.2⟩
    refine Tree.weaken (Tree.identify (B:=R.image Prod.snd)
      (Search.separates hd t.1) ?_ ?_) card_image_le
    · intro z _
      refine ⟨ramseyInput g t.1.val.1 t.1.val.2 (left z) (right z),
        ⟨_,_,t.1.property.ne,_,_,rfl⟩,?_⟩
      intro y hy ey
      rw [booleanEval_ramseyInput,ite_eq_left]
      have hh := ((test_iff _ _ _ _).mp hy.2).2
      exact ⟨congrArg left ey,congrArg right ey,ey ▸ hh⟩
    intro y hy
    obtain ⟨hn,hh⟩ := (test_iff _ _ _ _).mp hy.2
    exact mem_image.mpr ⟨(t.1,readPair t.1 y),mem_filter.mpr
      ⟨hl _ hy.1 _ (ha _ hn) ⟨rfl,hh⟩,rfl,hn⟩,rfl⟩

theorem tree (hd : 1 ≤ d) (hu : Covers g U) (hr : Repairs g d U A) :
    Tree (ramseyInputs (Positions m) K g) d Set.univ A.card :=
  search hd hu hr _ fun _ _ _ h _ => h

end Ramsey.Near

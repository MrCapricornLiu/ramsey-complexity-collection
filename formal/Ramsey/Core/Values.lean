module
public import Ramsey.Core.Signed
public import Ramsey.Mass.Result
public import Ramsey.Article

@[expose] public section

/-! # The minimum in the original clause model and in the indexed CNF -/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Finset
namespace Ramsey.Core

variable {m : ℕ} (g : RG m)

def subformulaSizes (G : SimpleGraph (Vert m)) : Set ℕ :=
  {u | ∃ U : Finset (Clause m), U.card = u ∧ (∀ C ∈ U, IsInput G C) ∧
    ¬∃ a, ∀ C ∈ U, Sat a C}

def indexed (t : ClauseIndex m) :=
  BinaryRamsey.clause (simple g) t.1.val.1 t.1.val.2 t.2.1 t.2.2

theorem minimum_equiv {u : ℕ} (hu : IsLeast (coreSizes (signed g)) u) :
    IsLeast (subformulaSizes (simple g)) u := by
  have hsmall {n : ℕ} (hn : n ∈ subformulaSizes (simple g)) : u ≤ n := by
    obtain ⟨U,rfl,hi,h⟩ := hn
    have hidx (C : U) : ∃ t : ClauseIndex m, indexed g t = C.val := by
      obtain ⟨i,j,hij,x,y,h'⟩ := hi C.val C.property
      exact ⟨(⟨(i,j),hij⟩,x,y),h'.symm⟩
    choose f hf using hidx
    refine le_trans (b:=(univ.image f).card) (hu.2 ?_) (card_image_le.trans (by simp))
    refine ⟨univ.image f,rfl,?_⟩
    rintro ⟨a,ha⟩
    apply h
    refine ⟨a,fun C hC => ?_⟩
    have hx : Sat a (indexed g (f ⟨C,hC⟩)) :=
      (signed_clause g _ a).mp (ha _ (mem_image_of_mem _ (mem_univ _)))
    rwa [hf] at hx
  obtain ⟨U,hU,h⟩ := hu.1
  have haux : (U.image (indexed g)).card ∈ subformulaSizes (simple g) := by
    refine ⟨U.image (indexed g),rfl,?_,?_⟩
    · intro C hC
      obtain ⟨t,_,rfl⟩ := mem_image.mp hC
      exact ⟨_,_,t.1.property,_,_,rfl⟩
    rintro ⟨a,ha⟩
    apply h
    exact ⟨a,fun t ht => (signed_clause g _ a).mpr (ha _ (mem_image_of_mem _ ht))⟩
  have he := le_antisymm (card_image_le.trans hU.le) (hsmall haux)
  exact ⟨he ▸ haux, fun _ hn => hsmall hn⟩

theorem least_exists (hu : Unsat (simple g)) :
    ∃ u, IsLeast (coreSizes (signed g)) u ∧ IsLeast (subformulaSizes (simple g)) u ∧
    u ≤ (3*m).choose 2 * (2^m)^2 := by
  have he : Fintype.card (ClauseIndex m) ∈ coreSizes (signed g) :=
    ⟨univ,card_univ,by simpa using signed_unsat g hu⟩
  have ht : (coreSizes (signed g)).Nonempty := ⟨_,he⟩
  have h : IsLeast (coreSizes (signed g)) (sInf (coreSizes (signed g))) :=
    ⟨Nat.sInf_mem ht,fun _ hv => Nat.sInf_le hv⟩
  exact ⟨_,h,minimum_equiv g h,(h.2 he).trans_eq (clause_index_card m)⟩

theorem typical_minimum {G : SimpleGraph (Vert m)} (h : Mass.Tight m G) :
    ∃ u, IsLeast (subformulaSizes G) u ∧
       m^2 * (2^m)^2 < 2^32*u ∧ u ≤ (3*m).choose 2 * (2^m)^2 := by
  obtain ⟨g,hg⟩ := representative G
  obtain ⟨u,_,hu,hc⟩ := least_exists g (hg.symm ▸ h.1.1)
  rw [hg] at hu
  refine ⟨u,hu,?_,hc⟩
  obtain ⟨U,rfl,hi,hn⟩ := hu.1
  by_contra! hs
  obtain ⟨a,_,ha⟩ := h.2.1 U hi hs false
  exact hn ⟨a,ha⟩

end Ramsey.Core

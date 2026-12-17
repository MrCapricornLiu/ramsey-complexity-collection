module
public import Ramsey.Implant.Expand
public import Ramsey.GraphModel

/-! # Links of a set of designated vertices -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

variable {ι X F : Type} [DecidableEq ι] [Field F]
    {g h : BitsGraph (ι × X)} {S T J V W : Finset ι} {i : ι} {z : X}
    {U : Submodule F (X → F)} {r : ℕ}

def graph (g : BitsGraph (ι × X)) := sampled (alwaysOn ι) (restrictRows Prod.mk g)

theorem adj {W : Type} {a b : W} {w : BitsGraph W} :
    w a b ≠ w b a ↔ edge w a b = true := by
  exact (show ∀ x y : Bool, x ≠ y ↔ xor x y = true by decide) _ _

theorem symmetric {W : Type} (g : BitsGraph W) (x y : W) :
    edge g x y = edge g y x := Bool.xor_comm _ _

omit [DecidableEq ι] in
theorem clique (x : ι → X) :
    (graph g).K S x ↔
      ∀ j ∈ S, ∀ l ∈ S, j ≠ l → edge g (j,x j) (l,x l) = true :=
  ⟨fun h _ hj _ hl hne => adj.mp (h.2 _ hj _ hl hne),
    fun h => ⟨fun _ _ => trivial,fun _ hj _ hl hne => adj.mpr (h _ hj _ hl hne)⟩⟩

def ordinary (J : Finset ι) (z : X) (i : ι) (x : X) : Prop := ¬ (i ∈ J ∧ x = z)

def links (g : BitsGraph (ι × X)) (V : Finset ι) (z : X) (i : ι) (x : X) : Prop :=
  ∀ j ∈ V, edge g (j,z) (i,x) = true

/-- Pin V and allow the designated vertices in W. -/
def stage (g : BitsGraph (ι × X)) (J : Finset ι) (z : X) (V W : Finset ι) :=
  active (graph g) (fun i x => (ordinary J z i x ∨ i ∈ W) ∧ links g V z i x)

def complete (g : BitsGraph (ι × X)) (J : Finset ι) (z : X) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → edge g (i,z) (j,z) = true

theorem pin (hc : complete g J z) (hi : i ∈ J) (hv : V ⊆ J) (hiv : i ∉ V)
    (hit : i ∈ S) (x : ι → X) (hx : x i = z) :
    (stage g J z V (insert i W)).K S x ↔ (stage g J z (insert i V) W).K (S.erase i) x := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨(graph _).shrink (erase_subset i S) ha,?_⟩
    intro j hj
    obtain ⟨hji,hj'⟩ := mem_erase.mp hj
    obtain ⟨ho,hl⟩ := hb j hj'
    refine ⟨by simpa [hji] using ho,?_⟩
    intro l h
    rcases mem_insert.mp h with rfl | h
    · simpa [hx] using (clique _).mp ha _ hit j hj' hji.symm
    exact hl l h
  · rintro ⟨ha,hb⟩
    have hh (j) (hj : j ∈ S) (hn : j ≠ i) : edge g (i,x i) (j,x j) = true := by
      rw [hx]
      exact (hb j (mem_erase.mpr ⟨hn,hj⟩)).2 i (mem_insert_self _ _)
    refine ⟨(clique _).mpr ?_,?_⟩
    · intro j hj l hl hjl
      by_cases h : j = i
      · subst j; exact hh l hl hjl.symm
      by_cases h' : l = i
      · subst l; rw [symmetric]; exact hh j hj hjl
      exact (clique _).mp ha _ (mem_erase.mpr ⟨h,hj⟩) _ (mem_erase.mpr ⟨h',hl⟩) hjl
    · intro j hj
      by_cases h : j = i
      · subst j
        refine ⟨.inr (mem_insert_self _ _),fun l hl => ?_⟩
        rw [hx]
        exact hc l (hv hl) i hi (fun e => hiv (e ▸ hl))
      obtain ⟨ho,hl⟩ := hb j (mem_erase.mpr ⟨h,hj⟩)
      exact ⟨ho.imp_right mem_insert_of_mem,fun l hl' => hl l (mem_insert_of_mem hl')⟩

theorem old {x : ι → X} (hx : i ∉ S ∨ x i ≠ z) :
    (stage g J z V (insert i W)).K S x → (stage g J z V W).K S x := by
  rintro ⟨ha,hb⟩
  refine ⟨ha,fun j hj => ⟨?_,(hb j hj).2⟩⟩
  rcases (hb j hj).1 with ho | hw
  · exact .inl ho
  rcases mem_insert.mp hw with rfl | hw
  · exact .inl fun h => hx.elim (fun hs => hs hj) (fun he => he h.2)
  exact .inr hw

theorem enlarge {x : ι → X} :
    (stage g J z V W).K S x → (stage g J z V (insert i W)).K S x := by
  rintro ⟨ha,hb⟩
  exact ⟨ha,fun j hj => ⟨(hb j hj).1.imp_right mem_insert_of_mem,(hb j hj).2⟩⟩

end Ramsey.Implant

module
public import Ramsey.AdaptiveCode.TransferGoal
public import Ramsey.AdaptiveCode.Sieve
public import Ramsey.AdaptiveCode.Lists
public import Ramsey.AdaptiveCode.Room

/-! # Restrict once for the edited pairs and the entire dictionary -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {V F C : Type} [Fintype V] [Field F]
  {m k r : ℕ} {R : V → V → Prop} {E : Finset (V × V)}
  {pool : Fin k → Finset V} {K : Family (Fin k) V}
  {W : Fin k → Submodule F (V → F)}

theorem avoid_errors [Fintype C]
    (h : Room m k r) (hu : Uniform R k r) (he : E.card ≤ 2^(2*m-4096*r+1))
    (hp : ∀ i, 2^(m-r) ≤ (pool i).card)
    (hd : ∀ i j, i ≠ j → Disjoint (pool i) (pool j))
    (hf : Fits R E pool K) (hw : ∀ i, Module.finrank F (W i) ≤ 2^r)
    (error : C → Fin k → Finset V)
    (hs : Fintype.card C ≤ 2^(1024*r^2))
    (ha : ∀ c i, (error c i).card ≤ 2^(m-4096*r)) :
    ∃ (P : Fin k → Domain r → V) (U : Submodule F (Domain r → F)),
      Lift K P (inside R P) ∧ Good R P W U (32*r) ∧
      ∀ c, ∃ B : Finset (Fin k), B.card < 16*r ∧ ∀ i ∉ B, ∀ x, P i x ∉ error c i := by
  obtain ⟨a,ℓ,_,cost⟩ := h.cost (ℓ := width k r) h.scheme_fit.1 (le_refl _) hs he
  obtain ⟨S,hS,hE,hbad⟩ := lists (Fin k) V C E error pool _ _ _ (16*r) a ℓ hp ha
    (by simpa only [Fintype.card_fin] using cost)
  obtain ⟨P,U,hP,hU⟩ := hu S (fun i => (hS i).2)
    (fun i j ij => (hd i j ij).mono (hS i).1 (hS j).1) F W hw
  refine ⟨P,U,?_,hU,?_⟩
  · intro T hT x hx
    exact hf _ hT _ (fun i _ => (hS i).1 (hP _ _))
      (fun i hi j hj ij => ⟨hx i hi j hj ij, hE i j ij _ (hP _ _) _ (hP _ _)⟩)
  · intro c
    refine ⟨_,hbad c,?_⟩
    intro i hi x hx
    exact hi (mem_filter.mpr ⟨mem_univ _, _, mem_inter.mpr ⟨hP _ x,hx⟩⟩)

omit [Fintype V] in
private lemma errors {g : Fin k → V → F} {e t : ℕ} (ha : Approx W e t g) :
    ∃ error : Fin k → Finset V, (∀ i, (error i).card ≤ e) ∧
      ∃ B : Finset (Fin k), B.card < t ∧
        ∀ i ∉ B, ∃ f ∈ W i, ∀ v ∉ error i, g i v = f v := by
  obtain ⟨B,hB,hf⟩ := ha
  have h : ∀ i, ∃ E : Finset V, E.card ≤ e ∧
      (i ∉ B → ∃ f ∈ W i, ∀ v ∉ E, g i v = f v) := by
    intro i
    by_cases hi : i ∈ B
    · exact ⟨∅,by simp,fun h => (h hi).elim⟩
    obtain ⟨f,hf,E,hE,he⟩ := hf i hi
    exact ⟨E,hE,fun _ => ⟨f,hf,he⟩⟩
  choose E hE h' using h
  exact ⟨E,hE,B,hB,h'⟩

theorem transfer : TransferGoal := by
  intro V _ m k r R E pool K h hu he hp hd hf F _ W hw
  have hq : 2 ≤ 32*r := by have := h.r_ge; omega
  constructor
  · obtain ⟨P,U,hl,⟨h1,hW,hr⟩,_⟩ := avoid_errors h hu he hp hd hf hw
      (fun _ : Empty => fun _ => ∅) (by simp) (by simp)
    apply sieve hq h1 hl hr
    intro c
    obtain ⟨B,hB,hc⟩ := c.property
    exact ⟨B,by omega,fun i hi => hW i _ (hc i hi)⟩
  · intro C _ D hs ha
    choose error herr hh using fun c => errors (ha c)
    obtain ⟨P,U,hl,⟨h1,hW,hr⟩,hg⟩ := avoid_errors h hu he hp hd hf hw error hs herr
    apply sieve hq h1 hl hr
    intro c
    obtain ⟨A,hA,hf⟩ := hh c
    obtain ⟨B,hB,hx⟩ := hg c
    refine ⟨A ∪ B,by have := card_union_le A B; omega,?_⟩
    intro i hi
    obtain ⟨f,hf,he⟩ := hf i (fun h => hi (mem_union_left _ h))
    have eq : (fun x => D c i (P i x)) = (fun x => f (P i x)) :=
      funext fun x => he _ (hx i (fun h => hi (mem_union_right _ h)) x)
    rw [eq]
    exact hW _ _ hf

end Ramsey.AdaptiveCode

module
public import Ramsey.Universal.Challenge
public import Ramsey.Critical.Cost

/-! # A full binary decision tree and a strict product upper bound -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Universal
open Parity (Point ProductProof)
variable {σ ι : Type} {B : ι → Clause σ}

theorem leaf (h : ¬ Satisfiable B) {C : Clause σ}
    (hu : ∀ x y, ¬ Sat x C → ¬ Sat y C → x = y) : Tree B C 2 := by
  have bad (x : Point σ) : ∃ i, ¬ Sat x (B i) := by
    by_contra! he
    exact h ⟨x,he⟩
  by_cases hx : ∃ x, ¬ Sat x C
  · obtain ⟨x,hx⟩ := hx
    obtain ⟨i,hi⟩ := bad x
    refine Tree.weaken (.input i) (fun y hy => ?_)
    by_contra hn
    exact hi ((hu y x hn hx) ▸ hy)
  obtain ⟨i,_⟩ := bad (fun _ => false)
  exact Tree.weaken (.input i) (fun y _ => by_contra fun hn => hx ⟨y,hn⟩)

theorem split (h : ¬ Satisfiable B) (U : Finset σ) (C : Clause σ)
    (hu : ∀ x y, ¬ Sat x C → ¬ Sat y C → (∀ z ∈ U, x z = y z) → x = y) :
    ∃ n, n+1 = 3 * 2^U.card ∧ Tree B C n := by
  induction U using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨2,by simp,leaf h (fun x y hx hy => hu x y hx hy (by simp))⟩
  | insert z U hz ih =>
    have branch (v : Bool) :
        ∃ n, n+1 = 3 * 2^U.card ∧ Tree B (insert (z,v) C) n := by
      apply ih
      intro x y hx hy he
      simp only [Sat,exists_mem_insert,not_or] at hx hy
      refine hu x y hx.2 hy.2 ?_
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ hx.1 hy.1
      exact he t ht
    obtain ⟨p,hp,hp'⟩ := branch false
    obtain ⟨q,hq,hq'⟩ := branch true
    refine ⟨_,?_,Tree.resolve z hp' hq'⟩
    rw [card_insert_of_notMem hz,pow_succ]
    omega

theorem complete [Fintype σ] (h : ¬ Satisfiable B) :
    ∃ n, n+1 = 3 * 2^Fintype.card σ ∧ Tree B ∅ n := by
  simpa using split h univ ∅ (fun x y _ _ he => funext fun z => he z (mem_univ _))

/-- The soundness argument uses only two-premise support containment. -/
theorem cover {n : ℕ} (L : Fin n → Set (Point σ))
    (hr : ∀ i, Initial B (L i) ∨ ∃ j k, j < i ∧ k < i ∧ L i ⊆ L j ∪ L k)
    (h : Satisfiable B) (i : Fin n) (hi : L i = Set.univ) : False := by
  obtain ⟨x,hx⟩ := h
  have none (t : Fin n) : x ∉ L t := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      rcases hr t with ⟨j,hj⟩ | ⟨j,k,hj,hk,hs⟩
      · exact fun ht => hj x ht (hx j)
      exact fun ht => (hs ht).elim (ih _ hj) (ih _ hk)
  exact none i (by rw [hi]; trivial)

theorem solution : Goal := by
  intro σ ι _ B
  refine ⟨complete,fun h => ⟨?_,?_⟩⟩
  · rintro n ⟨π⟩
    obtain ⟨i,hi⟩ := π.root
    exact cover π.line π.rule h i hi
  rintro w n ⟨π⟩
  obtain ⟨i,hi⟩ := π.root
  exact cover (fun j => {x | π.line j x ≠ 0}) π.rule h i (by simp [hi])

open Critical (failure failure_iff small_inputs single buy actual Tests)
open Submodule (span subset_span)
open Parity (Func K)

theorem count_solution : CountGoal := by
  intro σ ι _ B w u hd hu
  obtain ⟨U,rfl,hU⟩ := hu
  push Not at hU
  let T := U.image (failure ∘ B)
  have ha : (↑T : Set (Func σ)) ⊆ Core.inputs B := by
    intro f hf
    obtain ⟨i,_,he⟩ := mem_image.mp hf
    exact ⟨i,he⟩
  have ht : Tests T (span K (↑T : Set (Func σ))) := by
    refine ⟨fun f hf => subset_span hf,fun x => ?_⟩
    obtain ⟨i,hi,he⟩ := hU x
    exact ⟨_,mem_image_of_mem (failure ∘ B) hi,(failure_iff _ _).mpr he⟩
  obtain ⟨g,hg,_⟩ := ht.2 (fun _ => false)
  obtain ⟨s,hs,hle⟩ := buy (w:=w) ha
    (fun f hf => single (small_inputs hd f (ha hf))) ht
    ⟨g,hg,fun f hf _ => small_inputs hd f (ha hf)⟩
  rw [← actual]
  obtain ⟨n,π,hπ⟩ := hs
  have hc : T.card ≤ U.card := card_image_le
  have hp : 0 < T.card := card_pos.mpr ⟨g,hg⟩
  exact ⟨n,π,by omega,by omega⟩

end Ramsey.Universal

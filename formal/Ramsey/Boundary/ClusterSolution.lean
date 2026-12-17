module
public import Ramsey.Boundary.Essential

/-! # No expansion parameter reaches the inputs -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset BinaryRamsey
namespace Ramsey.Boundary

variable {m s d : ℕ} {G : SimpleGraph (Vertex m)}
  {α β F : Type} [Fintype β] [Field F]
  {f : Clause m → Assignment m → F} {C : Clause m} {c : ℝ}

theorem sat_put {b : Assignment m} {V : Finset (Variable m)} (a : Assignment m)
    (hh : ¬Hits V C) (h : Sat b C) : Sat (put V a b) C := by
  obtain ⟨e,he,hb⟩ := h
  refine ⟨e,he,Eq.trans ?_ hb⟩
  apply sum_congr rfl
  intro z hz
  have hx : z ∉ V := fun h => hh ⟨z,h,mem_biUnion.mpr ⟨_,he,hz⟩⟩
  simp [put,hx]

namespace Clusters

variable {A : Clusters G α β}

theorem local_sat (hf : Represents G f) (hr : A.respectful f)
    (hc : 0 < c) (he : A.expands s c) (S : Finset α) (hs : S.card ≤ s) :
    ∃ b, (∀ C ∈ A.Q, Sat b C) ∧ ∀ u ∈ S, ∀ C ∈ A.left u, Sat b C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · have hp : 0 < c * S.card :=
        mul_pos hc (by exact_mod_cast card_pos.mpr hn)
      have hp' : 0 < (A.outer S).card := by exact_mod_cast hp.trans_le (he S hn hs)
      obtain ⟨v,hv⟩ := card_pos.mp hp'
      obtain ⟨u,hu⟩ := (mem_filter.mp hv).2
      obtain ⟨a,hl,hq⟩ := hr.2 S u v hu
      obtain ⟨b,hb,hw⟩ := ih _ (erase_ssubset hu.1) (card_erase_le.trans hs)
      refine ⟨put (A.V v) a b,?_,?_⟩
      · intro C hC
        have hh := hf C ((A.cover C).mpr (.inl hC))
        apply (hh _).mp
        rcases hq C hC with h|h
        · exact h b
        exact (h b).trans ((hh b).mpr (hb C hC))
      intro w hW C hC
      by_cases ew : w = u
      · subst w
        exact (hf _ ((A.cover _).mpr (.inr ⟨_,hC⟩)) _).mp (hl C hC b)
      exact sat_put a (fun hx => ew (hu.2.2 w hW ⟨_,hC,hx⟩))
        (hw w (mem_erase.mpr ⟨ew,hW⟩) C hC)
    obtain ⟨b,hb⟩ := hr.1
    exact ⟨b,fun C hC => (hf _ ((A.cover C).mpr (.inl hC)) b).mp (hb C hC),
      fun w hw => (hn ⟨_,hw⟩).elim⟩

theorem edge_respects (hf : Represents G f) (hr : A.respectful f)
    {u : α} {v : β} (ht : A.touches u v) :
    ∃ a, Respects A.Q (A.V v) a ∧ ∀ C ∈ A.left u, Forces (A.V v) a C := by
  have hu : A.unique {u} u v := ⟨mem_singleton_self _,ht,fun _ h _ => mem_singleton.mp h⟩
  obtain ⟨a,hl,hq⟩ := hr.2 {u} u v hu
  have hh {C} (hC : IsInput G C) (h : ∀ b, f C (put (A.V v) a b) = 0) :
      Forces (A.V v) a C := by
    intro b hb
    have eq : put (A.V v) a b = b := by
      funext z
      by_cases hz : z ∈ A.V v <;> simp [put,hz]
      exact (hb z hz).symm
    exact (hf C hC b).mp (eq ▸ h b)
  refine ⟨a,?_,fun C hC => hh ((A.cover _).mpr (.inr ⟨_,hC⟩)) (hl _ hC)⟩
  intro C hC hx
  have hi := (A.cover C).mpr (.inl hC)
  exact hh hi ((hq C hC).resolve_right (essential hf hi hx a))

/-- Discard isolated variable groups by replacing them with empty sets.
Every remaining variable group admits a respecting assignment. -/
def clean (A : Clusters G α β) (v : β) :=
  if ∃ u, A.touches u v then A.V v else ∅

theorem grouping (hf : Represents G f) (hr : A.respectful f) :
    ∃ B : Grouping G α β 1, B.F = A.left ∧ B.Q = A.Q ∧
      ∀ S : Finset α, A.outer S ⊆ B.boundary S := by
  have ho (z) : (univ.filter fun v => z ∈ A.clean v).card ≤ 1 := by
    refine le_trans (card_le_card ?_) (A.overlap z)
    intro v hv
    have hz := (mem_filter.mp hv).2
    unfold clean at hz
    split at hz
    · exact mem_filter.mpr ⟨mem_univ _,hz⟩
    simp at hz
  have hh (v) : ∃ a, Respects A.Q (A.clean v) a := by
    by_cases hv : ∃ u, A.touches u v
    · rw [clean,ite_eq_left hv]
      obtain ⟨u,hu⟩ := hv
      obtain ⟨a,ha,_⟩ := edge_respects hf hr hu
      exact ⟨_,ha⟩
    rw [clean,ite_eq_right hv]
    refine ⟨fun _ => false,?_⟩
    intro C _ hx
    obtain ⟨z,hz,_⟩ := hx
    simp at hz
  let B : Grouping G α β 1 := ⟨A.left,A.Q,A.clean,A.inhabited,A.cover,ho,hh⟩
  refine ⟨B,rfl,rfl,?_⟩
  intro S v hv
  obtain ⟨u,hu,ht,ht'⟩ := (mem_filter.mp hv).2
  have eq : B.V v = A.V v := ite_eq_left (show ∃ u, A.touches u v from ⟨_,ht⟩)
  have ha (w) : B.adjacent w v ↔ A.touches w v := by
    unfold Grouping.adjacent touches
    rw [eq]
  have hr' : B.respectful u v := by
    unfold Grouping.respectful
    rw [eq]
    exact edge_respects hf hr ht
  exact mem_filter.mpr ⟨mem_univ _,u,hu,(ha u).mpr ht,hr',
    fun w hw hx => ht' w hw ((ha w).mp hx)⟩

theorem expansion [Fintype α] (hg : Unsat G) (hf : Represents G f)
    (hr : A.respectful f) (hs : 1 ≤ s) (hc : 0 < c) (he : A.expands s c) :
    c*s/2 ≤ 2*(m:ℝ)+1 := by
  obtain ⟨B,hb,hq,hsub⟩ := grouping hf hr
  have hl : B.LocallySat s := by
    unfold Grouping.LocallySat
    rw [hb,hq]
    exact local_sat hf hr hc he
  have hex : B.Expands s c 0 := by
    intro S hn hu
    rw [sub_zero]
    refine (he S (card_pos.mp hn) hu).trans ?_
    exact_mod_cast card_le_card (hsub S)
  simpa using B.expansion_cap hs hg hl (by decide) hc.le hex

end Clusters

theorem cluster_solution : ClusterGoal := by
  intro m G α β F _ _ _ A f s d c hm hg hf hr hs hc he hd
  have hu := Clusters.expansion hg hf hr hs hc he
  have hl := degree_bound hm hf hd
  have hl' : 2*(m:ℝ)+1 ≤ d := by exact_mod_cast hl
  exact ⟨hu,hl,by linarith⟩

end Ramsey.Boundary

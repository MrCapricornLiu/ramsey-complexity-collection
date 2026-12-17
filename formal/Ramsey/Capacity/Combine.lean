module
public import Ramsey.Capacity.Condition

/-! # Adding capacities and removing monochromatic classes -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m a b d K : ℕ} {F : Type} [Field F]
variable {A : Prem m F} {S T U : Set (Vert m)}

/-- It suffices that low-degree supports inside S cover the complement
of T in the parent domain. No test is required to be Boolean. -/
theorem join (hs : Cap A S a K) (ht : Cap A T b K) (hk : 2*m ≤ K)
    (test : ∀ x ∈ U, x ∉ T → ∃ f : Vert m → F,
      Local f d ∧ f x ≠ 0 ∧ ∀ y ∈ U, f y ≠ 0 → y ∈ S) :
    Cap A U (a+b) (K + (a+1)*d) := by
  intro I hi M D hd H
  have aux (r : ℕ) (Q : Finset (Positions m)) (hq : Q ⊆ I) (hr : Q.card + r = a+1)
      (N : Poly m F) (hn : N.totalDegree + (K + r*d) ≤ D)
      (hu : ∀ i ∈ I, Allowed A D N i U) (hl : ∀ i ∈ Q, Allowed A D N i S) :
      PC A D N := by
    induction r generalizing Q N with
    | zero => exact hs Q (by omega) N D (by omega) hl
    | succ r ih =>
      rw [Nat.succ_mul] at hn
      apply ht (I \ Q) (by rw [card_sdiff_of_subset hq]; omega) N D (by omega)
      intro i hh x hx
      obtain ⟨hii,hiq⟩ := mem_sdiff.mp hh
      by_cases hxu : x ∈ U
      · obtain ⟨f,hf,hfx,hsupp⟩ := test x hxu hx
        obtain ⟨p,hp⟩ := hf i
        have he : N.totalDegree + d + 2*m ≤ D := by omega
        apply hp.recover hfx he
        refine ih (insert i Q) (insert_subset hii hq)
          (by rw [card_insert_of_notMem hiq]; omega) (N*p) ?_ ?_ ?_
        · have := hp.degree
          have := totalDegree_mul N p
          omega
        · exact fun j hj => (hu j hj).weight hp.degree he
        · intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · intro y hy
            by_cases hyu : y ∈ U
            · exact hp.vanish (by_contra fun h => hy (hsupp y hyu h)) he
            · exact (hu j hii).weight hp.degree he y hyu
          · exact (hl j hj).weight hp.degree he
      exact hu i hii x hxu
  exact aux (a+1) ∅ (empty_subset _) (by simp) M hd H (by simp)

/-- Delete all classes in C at the cost of one seat and one low-degree
factor per class. The classes need not be disjoint. -/
theorem hide {ι : Type} (C : Finset ι) (R : ι → Vert m → Prop)
    (ht : Cap A T b K) (hk : 3*m ≤ K)
    (cover : ∀ x ∈ S, x ∉ T → ∃ c ∈ C, R c x)
    (test : ∀ c ∈ C, ∀ x ∈ S, R c x → ∃ f : Vert m → F,
      Local f d ∧ f x ≠ 0 ∧ ∀ y ∈ S, R c y → ∀ z ∈ S, f z ≠ 0 →
       ∀ i j : Positions m, i ≠ j → forbid i j z y ∈ A) :
    Cap A S (b+C.card) (K + C.card*d) := by
  induction C using Finset.strongInductionOn generalizing S with
  | _ C ih =>
    intro I hi M D hd H
    apply ht I (by omega) M D (by omega)
    intro i hii x hx
    by_cases hxs : x ∈ S
    · obtain ⟨c,hc,hcx⟩ := cover x hxs hx
      obtain ⟨f,hf,hfx,hbad⟩ := test c hc x hxs hcx
      obtain ⟨p,hp⟩ := hf i
      let S' := {y ∈ S | ¬ R c y}
      have hcov (y) (hy : y ∈ S') (hyt : y ∉ T) : ∃ a ∈ C.erase c, R a y := by
        obtain ⟨a,ha,hay⟩ := cover y hy.1 hyt
        exact ⟨a,mem_erase.mpr ⟨fun he => hy.2 (he ▸ hay),ha⟩,hay⟩
      have hsub := ih (C.erase c) (erase_ssubset hc) hcov (by
        intro a ha y hy hay
        obtain ⟨g,hg,hgy,hg'⟩ := test a (mem_of_mem_erase ha) y hy.1 hay
        exact ⟨g,hg,hgy,fun v hv hav z hz => hg' v hv.1 hav z hz.1⟩)
      have he := card_erase_add_one hc
      rw [← he, Nat.succ_mul] at hd
      have hm : M.totalDegree + d + 3*m ≤ D := by omega
      apply hp.recover hfx (by omega)
      refine hsub (I.erase i) (by have := card_erase_add_one hii; omega) (M*p) D ?_ ?_
      · have := hp.degree
        have := totalDegree_mul M p
        omega
      intro j hj y hy
      obtain ⟨hne,hjI⟩ := mem_erase.mp hj
      by_cases hys : y ∈ S
      · have hcy : R c y := by_contra fun h => hy ⟨hys,h⟩
        exact hp.kill (H i hii) hm fun z hz hfz => hbad y hys hcy z hz hfz i j hne.symm
      exact (H j hjI).weight hp.degree (by omega) y hys
    exact H i hii x hxs

end Ramsey.Capacity

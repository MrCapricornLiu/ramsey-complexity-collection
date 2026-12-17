module
public import Ramsey.Boundary.Incidence
public import Ramsey.Boundary.ClusterSolution
public import Ramsey.SingleZero

/-! # Formal polynomial incidence and clause incidence agree under respect -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey Finset
namespace Ramsey.Boundary
variable {m s : ℕ} {G : SimpleGraph (Vertex m)} {α β F : Type}
  [Fintype β] [Field F] {A : Clusters G α β} {P : Equations m F}
  {u : α} {v : β} {C : Clause m} {c : ℝ}

/-- Formal variables include every bit on which the zero set depends. -/
theorem support_subset (hf : Represents G (values P)) (hc : IsInput G C) :
    vars C ⊆ (P C).vars := by
  intro z hz
  by_contra h
  apply essential hf hc (V:={z}) ⟨z,mem_singleton_self _,hz⟩ (fun _ => false)
  intro x
  unfold values booleanEval MvPolynomial.eval
  refine MvPolynomial.eval₂Hom_congr' rfl ?_ rfl
  intro y hy _
  have he : y ≠ z := by rintro rfl; exact h hy
  simp [put,he]

namespace Clusters

theorem incident_iff (hf : Represents G (values P)) (hr : A.respectsPoly P)
    (u : α) (v : β) : A.incident P u v ↔ A.touches u v := by
  constructor
  · intro h
    have hu : A.uniquePoly P {u} u v :=
      ⟨mem_singleton_self _,h,fun _ hx _ => mem_singleton.mp hx⟩
    obtain ⟨a,ha,_⟩ := hr.2 _ _ _ hu
    obtain ⟨C,hC⟩ := A.inhabited u
    have hc := (A.cover C).mpr (.inr ⟨u,hC⟩)
    refine ⟨C,hC,?_⟩
    by_contra hn
    obtain ⟨x,hx⟩ := exists_falsifying hc
    have hp := (hf C hc _).mp (ha C hC x)
    have hh := sat_put x hn hp
    have eq : put (A.V v) x (put (A.V v) a x) = x := by
      funext z; by_cases hz : z ∈ A.V v <;> simp [put,hz]
    exact hx (eq ▸ hh)
  · rintro ⟨C,hC,z,hz,hz'⟩
    exact ⟨C,hC,z,hz,support_subset hf ((A.cover C).mpr (.inr ⟨u,hC⟩)) hz'⟩

theorem from_polynomials (hf : Represents G (values P)) (hr : A.respectsPoly P)
    (he : A.expandsPoly P s c) :
    A.respectful (values P) ∧ A.expands s c := by
  have eq (S u v) : A.uniquePoly P S u v ↔ A.unique S u v := by
    simp only [uniquePoly,unique,incident_iff hf hr]
  refine ⟨⟨hr.1,fun S u v h => hr.2 S u v ((eq S u v).mpr h)⟩,?_⟩
  intro S hn hs
  have h : A.outerPoly P S = A.outer S := by
    ext v
    simp only [outerPoly,outer,mem_filter,eq]
  exact h ▸ he S hn hs

end Clusters

theorem incidence_solution : IncidenceGoal := by
  intro m G α β F _ _ _ A P s d c hm hg hf hr hs hc he hd
  obtain ⟨hr',he'⟩ := Clusters.from_polynomials hf hr he
  exact ⟨Clusters.incident_iff hf hr,
    cluster_solution m G α β F A (values P) s d c hm hg hf hr' hs hc he'
      (fun C h => booleanEval_mem_rm _ (hd C h))⟩

end Ramsey.Boundary

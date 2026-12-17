module
public import Ramsey.Slice.Force
public import Ramsey.Slice.Pad
public import Ramsey.LowSupport

/-! # Certifying the excess on a copy of the design in any labeling -/

@[expose] public section
noncomputable section
open scoped Classical
open Function BinaryRamsey Finset
namespace Ramsey.Slice

variable {m l : ℕ} {U : Type} {g : RG m} {G : SimpleGraph (Vert m)}

theorem absent {P : SimpleGraph U} (h : ∀ S b, Hom P.Adj S b → S.card < 3*m)
    (e : Vert m ≃ U) (hg : simple g = P.comap e) : ¬ RamseyBad (Positions m) g := by
  rintro ⟨x,b,hx,he⟩
  let y := e ∘ x
  have hy : Injective y := e.injective.comp hx
  have hs : Hom P.Adj (univ.image y) b := by
    intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    change (P.comap e).Adj (x i) (x j) ↔ b = true
    rw [← hg,simple_adj,he i j (fun h' => hne (congrArg y h'))]
  have h' := h _ _ hs
  rw [card_image_of_injective _ hy,card_univ,Fintype.card_fin] at h'
  exact lt_irrefl _ h'

variable {I J X B A : Type} [Fintype B] [DecidableEq B] [Fintype I]
  [Fintype J] [DecidableEq J] [Fintype X] [Fintype A]

theorem on_copy (D : Design I J X B A l)
    (hm : 2^24 ≤ m) (hi : Fintype.card I + Fintype.card J + 1 = 3*m)
    (hj : Fintype.card J = scale m) (hx : Fintype.card X = 2^(64*scale m))
    (ha : Fintype.card A ≤ 1026*scale m)
    (P : SimpleGraph U) (hP : ∀ S b, Hom P.Adj S b → S.card < 3*m)
    (f : Block I J X B → U) (hf : ∀ u v, D.link u v → P.Adj (f u) (f v))
    (e : Vert m ≃ U) : Large (P.comap e) := by
  obtain ⟨p,hp⟩ := representative (P.comap e)
  have h := absent hP e hp
  have hu : Unsat (simple p) := unsat_of_not_bad (Equiv.refl _) p h
  obtain ⟨u,_,hmin,_⟩ := Core.least_exists p hu
  obtain ⟨hc,hd⟩ := (Parity.no_homogeneous_iff p (3*m)).mpr h
  rw [hp] at hu hmin hc hd
  refine ⟨hu,hc,hd,u,hmin,fun g hg => ?_⟩
  rw [← hg] at hu hmin
  obtain ⟨v,hv,hv',_⟩ := Core.least_exists g hu
  obtain rfl : u = v := hmin.unique hv'
  have hlink (a b) (h' : D.link a b) : edge g (e.symm (f a)) (e.symm (f b)) = true := by
    rw [← simple_adj,hg]
    simpa using hf _ _ h'
  refine ⟨fun _ _ h' => force hm hi hj hx ha
    (D.layout (e.symm ∘ f) hlink) D.graph.symm D.graph.linear hv h',fun a hw => ?_⟩
  refine ⟨?_,(Core.ramsey_products (by omega : 1 ≤ a) (by omega) hv).1⟩
  have hs := Critical.short _ _ _ _ _ hv (fun i => (Critical.full_width g i).trans hw)
  simpa [Variable,Position] using hs

end Ramsey.Slice

module
public import Ramsey.CliqueLift.Tags

/-! # Bounding monochromatic cliques confined to one block -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

namespace Glue
variable {V : Type} {k q p B j D r : ℕ} {U : Finset (Fin k)}
    {A : Blocks k q p B j D U V} (G : Glue A) {c : Fin k}
    {S : Finset (Fin D × V)} {x y : Fin D × V}

theorem same_block (h : Mono G.edge c S) (hx : x ∈ S) (hy : y ∈ S)
    (he : c ∈ A.active x.1 ↔ c ∈ A.active y.1) : x.1 = y.1 := by
  by_contra hne
  have u := G.opposite x y hne
  rw [h x hx y hy (fun e => hne (congrArg Prod.fst e))] at u
  rcases u with u|u
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp u
    exact hb (he.mp ha)
  obtain ⟨ha,hb⟩ := mem_sdiff.mp u
  exact hb (he.mpr ha)

/-- If all vertices have the same role in this colour, discard the common
block coordinate and apply a bound to the resulting child clique. -/
theorem inside_bound (h : Mono G.edge c S)
    (he : ∀ x ∈ S, ∀ y ∈ S, c ∈ A.active x.1 ↔ c ∈ A.active y.1)
    (bound : ∀ i T, Mono (A.child i).edge c T → (∀ t ∈ T, (i,t) ∈ S) → T.card ≤ r) :
    S.card ≤ r := by
  rcases S.eq_empty_or_nonempty with h₀|⟨z,hz⟩
  · simp [h₀]
  have one (x) (hx : x ∈ S) := G.same_block h hx hz (he x hx z hz)
  have linear : Set.InjOn Prod.snd (S : Set (Fin D × V)) := by
    intro x hx y hy hu
    exact Prod.ext ((one x hx).trans (one y hy).symm) hu
  have embed (v) (hv : v ∈ S.image Prod.snd) : (z.1,v) ∈ S := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rwa [← one x hx,Prod.mk.eta]
  rw [← card_image_of_injOn linear]
  apply bound z.1 _ _ embed
  intro u hu v hv huv
  rw [← G.inside]
  exact h _ (embed u hu) _ (embed v hv) (fun e => huv (congrArg Prod.snd e))

theorem coarse : Partition G.edge q A.tag := by
  intro c S h z hz
  apply G.inside_bound h (fun x hx y hy => A.agree ((hz x hx).trans (hz y hy).symm))
  intro i T ht hin
  apply (A.child i).coarse c T ht (Blocks.lower z)
  intro t h
  exact (A.lower_tag c (i,t)).symm.trans (congrArg Blocks.lower (hz _ (hin t h)))

theorem fine : Partition G.edge p A.label := by
  intro c S h z hz
  have first (x) (hx : x ∈ S) : A.tag c x = z.1 := congrArg Prod.fst (hz x hx)
  apply G.inside_bound h (fun x hx y hy => A.agree ((first x hx).trans (first y hy).symm))
  intro i T ht hin
  apply (A.child i).fine c T ht (Blocks.lower z.1,z.2)
  intro t h
  have ht' := hin t h
  have ho := congrArg Prod.snd (hz (i,t) ht')
  exact Prod.ext ((A.lower_tag c (i,t)).symm.trans (congrArg Blocks.lower (first _ ht'))) ho

end Glue

end Ramsey.CliqueLift

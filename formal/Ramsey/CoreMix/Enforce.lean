module
public import Ramsey.CoreMix.Finite
public import Ramsey.CoreMix.Sizes
public import Ramsey.CorePartition.Seed
public import Ramsey.ReserveJanson.RatesGoal

/-! # From a successful capacity test to a record obstruction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Index Token Tuple Forbidden bucketSize)
variable {m q L M : ℕ} {d a : ℝ} {f : Front}
  {T : Fin (3*m) → Finset (Fin q)} {K : Fin (3*m) → Finset (Index (3*m))}
  {i : Fin (3*m)}

open ReserveJanson (bucketRates bucketCost Opposite Covers)
variable {G V : Type} [Fintype G] {D : Fin (3*m) → Fin (3*m) → ℝ}
  {g : Fin (3*m) → G} {E : G → G → Prop} {graph : BitsGraph V}
  {R : Forbidden (3*m) V} {e : Fin (3*m) → Fin q → V}
  {A : Table (Fin (3*m)) (Fin q)} {c : Bool} {C : ℝ}

omit [Fintype G] in
theorem reserved_symm (g : Fin (3*m) → G) (hs : ∀ a b, E a b ↔ E b a)
    (i j : Fin (3*m)) : reserved g E i j = reserved g E j i := by
  simp only [reserved,hs (g i) (g j)]

theorem certify (r : Regime m q L M f d a) (he : Injective (uncurry e))
    (hA : Masked f.b R e A)
    (hT : ∀ j, q ≤ 2*m^2 * (T j).card)
    (hd : Prepared f.b.ν M A C (flat T) g E D)
    (hc : ∀ S, mass (charge D) S ≤ f.b.z * S.card) :
    ReserveJanson.Prepared q L f.b.s f.minimum f.floor f.b.T R := by
  have h₁ (j l : Fin (3*m)) (u v : Fin q) :
      rest A D (reserved g E) j l u v = rest A D (reserved g E) l j v u := by
    rw [rest,rest,reserved_symm g hd.symmetric,hA.template.symm j l,hd.model.symm j l]
  have h₂ (j l : Fin (3*m)) (u v : Fin q) :
      |rest A D (reserved g E) j l u v| ≤ 1 := by
    have hu : |A j l u v - D j l| ≤ 1 :=
      abs_le.mpr (by constructor <;> linarith only [hA.template.hi j l u v,
        hA.template.lo j l u v,hd.model.lo j l,hd.bound j l])
    by_cases hx : E (g j) (g l)
    · simp [rest,reserved,flag,hx]
    simpa [rest,reserved,flag,hx] using hu
  have hk : 0 < 3*m := by have := r.positive.1; omega
  obtain ⟨K,active,code,Z,U,sl,h⟩ := CorePartition.seed hk r.positive.2.2 hd.groups r.cap
    he hd.irreflexive hd.symmetric (fun i => fits_group r (hT i)) h₁ h₂ hd.cycles
  exact combine hk r.positive.2.1 r.valid hA hd hc sl (sizes r hT sl.controls) h

theorem fails (r : Regime m (bucketSize m) L M f d a) (hg : Typical m L f a graph)
    {e : Fin (3*m) → Fin (bucketSize m) → V}
    {A : Table (Fin (3*m)) (Fin (bucketSize m))}
    {T : Fin (3*m) → Finset (Fin (bucketSize m))}
    (hr : Opposite (edge graph) c R) (hv : Covers R) (he : Injective (uncurry e))
    (hA : Masked f.b R e A)
    (hT : ∀ j, bucketSize m ≤ 2*m^2 * (T j).card)
    (hd : Prepared f.b.ν M A C (flat T) g E D) :
    ¬ ∀ S, mass (charge D) S ≤ f.b.z * S.card :=
  fun hc => hg.2 ⟨c,R,hr,hv,certify r he hA hT hd hc⟩

end Ramsey.CoreMix

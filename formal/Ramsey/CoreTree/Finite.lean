module
public import Ramsey.CoreTree.Scan
public import Ramsey.ReserveJanson.FirstPositions
public import Ramsey.Core.Minimum

/-! # Unshared refutations from a shorter tuple obstruction -/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.CoreTree
open Local ReserveJanson

variable {m k d L : ℕ} {g : RG m}

def firstPair (h : k ≤ 3*m) (p : PricePair k) : Pairs m :=
  ⟨(Fin.castLE h p.1.1, Fin.castLE h p.1.2), (Fin.castLE_lt_castLE_iff h).mpr p.2⟩

theorem exhausted (hk : k ≤ 3*m) (hbad : ¬ RamseyBad (Fin k) g) :
    Exhausts g (firstPair hk) := by
  intro x
  let y : Position m → Vertex m := fun i b => x (some (i,b))
  obtain ⟨t,ht,hs⟩ := first_cover hk hbad (x none) y
  obtain ⟨⟨p,u,v⟩,_,rfl⟩ := mem_map.mp ht
  obtain ⟨hu,hv,h⟩ := hs
  change y (firstPair hk p).1.1 = u at hu
  change y (firstPair hk p).1.2 = v at hv
  subst u v
  exact ⟨p,h⟩

theorem simulate (ht : Tree (ramseyInputs (Positions m) (ZMod 2) g) d Set.univ L) :
    Trees g d L := by
  obtain ⟨n,hn,t⟩ := ht.clauseTree
  refine ⟨ht,n,hn,t,t.respc,?_⟩
  have h := t.products
  rw [supported_ramsey] at h
  exact h

theorem finite : FiniteGoal := by
  intro m k d g hk hm hd hp hbad
  have h := scan hp hm hd (exhausted hk hbad)
  have hc : Fintype.card (PricePair k) = k.choose 2 := by
    unfold PricePair
    rw [Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]
  rw [hc] at h
  exact simulate h

end Ramsey.CoreTree

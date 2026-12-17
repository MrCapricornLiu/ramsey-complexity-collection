module
public import Ramsey.CorePartition.SeedGoal

/-! # Encoding equal subdomains and bounding the size of a single symbol fibre -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

open ReserveJanson (Index Token Placement)

variable {J V : Type} {K : Finset J} {L n q : ℕ}

abbrev Slot (K : Finset J) (L n : ℕ) := (↥K → Fin L) × Fin n

def active (f : Slot K L n ↪ V) (v : V) := ∃ x, f x = v

def letter (hL : 0 < L) (f : Slot K L n ↪ V) (v : V) (j : J) : Fin L :=
  if hv : active f v then
    if hj : j ∈ K then (Classical.choose hv).1 ⟨j,hj⟩ else ⟨0,hL⟩
  else ⟨0,hL⟩

theorem letter_image (hL : 0 < L) (f : Slot K L n ↪ V) (x : Slot K L n) (j : ↥K) :
    letter hL f (f x) j.1 = x.1 j := by
  have hx : active f (f x) := ⟨x,rfl⟩
  have hx' : Classical.choose hx = x := f.injective (Classical.choose_spec hx)
  rw [letter,dite_eq_left hx,dite_eq_left j.2,hx']

theorem balanced (hL : 0 < L) (f : Slot K L n ↪ Fin q) (j : J) (hj : j ∈ K) (b : Fin L) :
    L * (univ.filter (fun v => active f v ∧ letter hL f v j = b)).card ≤ q := by
  let S := univ.filter (fun v => active f v ∧ letter hL f v j = b)
  let pos : ↥K := ⟨j,hj⟩
  let read (x : ↥S) := Classical.choose (mem_filter.mp x.2).2.1
  have hr (x : ↥S) : f (read x) = x.1 := Classical.choose_spec (mem_filter.mp x.2).2.1
  have hb (x : ↥S) : (read x).1 pos = b := by
    rw [← letter_image hL f (read x) pos,hr]
    exact (mem_filter.mp x.2).2.2
  let change (p : Fin L × ↥S) :=
    f (Function.update (read p.2).1 pos p.1, (read p.2).2)
  have hinj : Function.Injective change := by
    rintro ⟨a,x⟩ ⟨c,y⟩ h
    obtain ⟨hu,hn⟩ := Prod.mk.inj (f.injective h)
    have hac : a = c := by simpa using congrFun hu pos
    have he : read x = read y := by
      refine Prod.ext ?_ hn
      funext t
      by_cases ht : t = pos
      · rw [ht,hb,hb]
      simpa only [Function.update_of_ne ht] using congrFun hu t
    have hxy : x = y := Subtype.ext ((hr x).symm.trans ((congrArg f he).trans (hr y)))
    exact Prod.ext hac hxy
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,S]
    using Fintype.card_le_of_injective change hinj

end Ramsey.CorePartition

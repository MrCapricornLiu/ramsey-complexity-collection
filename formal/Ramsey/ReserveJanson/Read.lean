module
public import Ramsey.ReserveJanson.CoverGoal

/-! # Reading the XOR graph in the directed slots of one reservation -/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {k q : ℕ}

def slot (e : Fin k → Fin q → V) (p : Index k) (a b : Fin q) : V × V :=
  (e p.1 a, e p.2 b)

theorem distinct_slot {e : Fin k → Fin q → V} (he : Injective (uncurry e))
    (F : Finset (Index k)) : Distinct F (slot e) := by
  intro p _ u _ a b c d h
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  have h₁ : (p.1,a) = (u.1,c) := he ha
  have h₂ : (p.2,b) = (u.2,d) := he hb
  exact ⟨Prod.ext (Prod.mk.inj h₁).1 (Prod.mk.inj h₂).1, (Prod.mk.inj h₁).2,
    (Prod.mk.inj h₂).2⟩

def uses (e : Fin k → Fin q → V) (F : Finset (Index k)) (u v : V) : Prop :=
  ∃ p ∈ F, ∃ a b, e p.1 a = u ∧ e p.2 b = v

/-- A malformed record might request both directions. In that case leave
both bits unchanged. The readout is a permutation for every record. -/
def rotate (e : Fin k → Fin q → V) (F : Finset (Index k)) (c : Bool)
    (g : BitsGraph V) (u v : V) : Bool :=
  if uses e F u v ∧ ¬ uses e F v u then xor (edge g u v) (!c) else g u v

theorem rotate_twice (e : Fin k → Fin q → V) (F : Finset (Index k)) (c : Bool) :
    Involutive (rotate e F c) := by
  intro g
  funext u v
  by_cases h : uses e F u v ∧ ¬ uses e F v u
  · have hn : ¬ (uses e F v u ∧ ¬ uses e F u v) := fun t => h.2 t.1
    simp only [rotate, edge, ite_eq_left h, ite_eq_right hn]
    cases c <;> cases g u v <;> cases g v u <;> rfl
  simp only [rotate, ite_eq_right h]

def readBits (e : Fin k → Fin q → V) (F : Finset (Index k)) (c : Bool) :
    BitsGraph V ≃ (V × V → Bool) :=
  (Involutive.toPerm _ (rotate_twice e F c)).trans (Equiv.curry _ _ _).symm

theorem read_slot {e : Fin k → Fin q → V} {F : Finset (Index k)} (he : Injective (uncurry e))
    (ho : ∀ p ∈ F, p.1 < p.2) (c : Bool) (g : BitsGraph V) (p : Index k)
    (hp : p ∈ F) (a b : Fin q) :
    readBits e F c g (slot e p a b) = true ↔ edge g (e p.1 a) (e p.2 b) = c := by
  have hu : uses e F (e p.1 a) (e p.2 b) := ⟨p,hp,a,b,rfl,rfl⟩
  have hv : ¬ uses e F (e p.2 b) (e p.1 a) := by
    rintro ⟨u,hu,x,y,hx,hy⟩
    have h₁ : (u.1,x) = (p.2,b) := he hx
    have h₂ : (u.2,y) = (p.1,a) := he hy
    have hl := ho u hu
    rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1] at hl
    exact (ho p hp).asymm hl
  change rotate e F c g (e p.1 a) (e p.2 b) = true ↔ _
  rw [rotate, ite_eq_left (And.intro hu hv)]
  cases c <;> cases edge g (e p.1 a) (e p.2 b) <;> decide

theorem read : ReadGoal := by
  intro V k q e F c he ho
  exact ⟨distinct_slot he F, readBits e F c, read_slot he ho c⟩

end Ramsey.ReserveJanson

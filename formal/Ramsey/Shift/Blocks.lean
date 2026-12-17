module
public import Ramsey.Shift.Challenge

/-! # Break a possibly nonlinear code into small blocks -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Shift
open Parity (K)

variable {I X H A B : Type} {C : X → I → Bool}

structure Tags (C : X → I → Bool) (H A : Type) where
  tag : H → X → A
  separate : ∀ x y, (∀ h, tag h x = tag h y) → x = y
  locate : ∀ h x y, tag h x ≠ tag h y → ∃ i, C x i ≠ C y i ∧
    ∀ u v, tag h u = tag h v → C u i = C v i

def split (hc : Injective C) (e : I ↪ H × B) (φ : (B → Bool) ≃ A) :
    Tags C H A := by
  let t (x : X) := Function.extend e (C x) (fun _ => false)
  have at_i (x) (i) : t x (e i) = C x i := e.injective.extend_apply _ _ _
  let g (h : H) (x : X) := φ (fun b => t x (h,b))
  have factor (i : I) (u v) (he : g (e i).1 u = g (e i).1 v) : C u i = C v i := by
    rw [← at_i,← at_i]
    exact congrFun (φ.injective he) (e i).2
  refine ⟨g,fun x y h => hc (funext fun i => factor i x y (h _)),?_⟩
  intro h x y hne
  obtain ⟨b,hb⟩ := Function.ne_iff.mp
    (show (fun b => t x (h,b)) ≠ fun b => t y (h,b) from fun e' => hne (congrArg φ e'))
  have hex : ∃ i, e i = (h,b) := by
    by_contra hno
    simp [t,hno] at hb
  obtain ⟨i,hi⟩ := hex
  change t x (h,b) ≠ t y (h,b) at hb
  rw [← hi,at_i,at_i] at hb
  refine ⟨i,hb,fun u v huv => factor i u v ?_⟩
  rwa [hi]

variable [Fintype I]

def readBit (C : X → I → Bool) (g : I → K) (x y : X) : K :=
  ∑ i, if C x i = C y i then 0 else g i

theorem probe (T : Tags C H A) (h : H) (a : A) (y : X) :
    ∃ g : I → K, ∀ x, (T.tag h x = T.tag h y → readBit C g x y = 0) ∧
      (T.tag h x = a → a ≠ T.tag h y → readBit C g x y = 1) := by
  by_cases same : a = T.tag h y
  · exact ⟨0,by simp [readBit,same]⟩
  by_cases present : ∃ x, T.tag h x = a
  · obtain ⟨z,rfl⟩ := present
    obtain ⟨i,hi,det⟩ := T.locate h z y same
    let G (j : I) : K := if j = i then 1 else 0
    have he (x) : readBit C G x y = if C x i = C y i then 0 else 1 := by
      rw [readBit,Fintype.sum_eq_single i (fun j e => by simp [G,e])]
      simp [G]
    refine ⟨G,fun x => ⟨fun e => ?_,fun e _ => ?_⟩⟩
    · rw [he,ite_eq_left (det _ _ e)]
    rw [he,ite_eq_right (fun he' => hi ((det x z e).symm.trans he'))]
  refine ⟨0,fun x => ⟨by simp [readBit],fun e => (present ⟨x,e⟩).elim⟩⟩

end Ramsey.Shift

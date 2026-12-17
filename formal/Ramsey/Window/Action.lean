module
public import Ramsey.Window.Shear

/-! # The coordinate permutation induced by an affine involution -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Channel (Auto Moves Many)
open Local (left right)
variable {m r : ℕ}

/-- Record both possible orientations. -/
def Has (i : Ix m) (u v : Vert m) : Prop :=
  (i.val.1 = u ∧ i.val.2 = v) ∨ (i.val.1 = v ∧ i.val.2 = u)

theorem Has.self (i : Ix m) : Has i i.val.1 i.val.2 := .inl ⟨rfl,rfl⟩

theorem Has.eq {i j : Ix m} (e : Has i j.val.1 j.val.2) : i = j := by
  rcases e with ⟨h,k⟩|⟨h,k⟩
  · exact Subtype.ext (Prod.ext h k)
  · have hi := i.property
    rw [h,k] at hi
    exact (j.property.not_ge hi.le).elim

theorem Has.swap {i : Ix m} {u v : Vert m} (h : Has i u v) : Has i v u :=
  Or.symm h

theorem orient {u v : Vert m} (h : u ≠ v) : ∃ i, Has i u v := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin _).injective.ne h) with h|h
  · exact ⟨⟨(u,v),h⟩,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(v,u),h⟩,.inr ⟨rfl,rfl⟩⟩

theorem induce {f : Vert m → Vert m} (h : Involutive f) :
    ∃ e : Equiv.Perm (Ix m), Involutive e ∧ ∀ i, Has (e i) (f i.val.1) (f i.val.2) := by
  choose t ht using fun i : Ix m => orient (h.injective.ne (diff i))
  have hi : Involutive t := by
    intro i
    have h' := ht (t i)
    rcases ht i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,h,h] at h'
    · exact h'.eq
    · exact h'.swap.eq
  exact ⟨⟨t,t,hi,hi⟩,hi,ht⟩

theorem shift_auto (r : ℕ) {u v : Vert m} {A : Vert m → Bool} (h : Test A)
    (e : A u = A v) : ∃ a : Equiv.Perm (Ix m), Auto (S m r) a ∧
    ∀ i, Has (a i) (shift A u v i.val.1) (shift A u v i.val.2) := by
  let f := shift A u v
  obtain ⟨a,hi,ha⟩ := induce (shift_inv h e)
  have hd : ∀ z ∈ S m r, z ∘ a ∈ S m r := by
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨_,shift_mem (u:=u) (v:=v) h hg,?_⟩
    funext i
    change g (pt (f i.val.1) (f i.val.2)) = g (pt (a i).val.1 (a i).val.2)
    rcases ha i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    exact ((congrArg g (rev_pt (f i.val.2) (f i.val.1)).symm).trans (hg.2 _))
  refine ⟨a,fun z => ⟨fun hz => ?_,hd z⟩,ha⟩
  have he : (z ∘ a) ∘ a = z := funext fun i => congrArg z (hi i)
  exact he ▸ hd _ hz

theorem moves (m r : ℕ) : Moves (S m r) := by
  intro i j
  let f := shift (fun _ => true) i.val.1 j.val.1
  have ha : f i.val.1 = j.val.1 := shifted rfl
  have hb : j.val.1 ≠ f i.val.2 := by
    rw [← ha]
    exact (shift_inv (constant _) rfl).injective.ne (diff i)
  obtain ⟨A,hA,h₁,h₂,h₃⟩ := one_two hb (diff j)
  have hc : shift A (f i.val.2) j.val.2 j.val.1 = j.val.1 := by simp [shift,h₁]
  have hd : shift A (f i.val.2) j.val.2 (f i.val.2) = j.val.2 := shifted h₂
  obtain ⟨a,ha₁,ha₂⟩ := shift_auto r (u:=i.val.1) (v:=j.val.1) (constant true) rfl
  obtain ⟨b,hb₁,hb₂⟩ := shift_auto r hA (h₂.trans h₃.symm)
  refine ⟨a.trans b,fun z => (ha₁ (z ∘ b)).trans (hb₁ z),?_⟩
  have h₄ : Has (a i) (f i.val.1) (f i.val.2) := ha₂ i
  have h₅ := hb₂ (a i)
  rcases h₄ with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k,ha,hc,hd] at h₅
  · exact h₅.eq
  · exact h₅.swap.eq

end Ramsey.Window

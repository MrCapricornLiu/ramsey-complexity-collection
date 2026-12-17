module
public import Ramsey.CellDag.Regions

/-! # Branching on any covering family of single-position tests -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey Local CellTree

variable {m n k : ℕ} {g : RG m} {L : Rows g n} {S : Set (Assignment m)}
  {α : Type} {J : Bool → Finset (Vert m)}

def Halves (J : Bool → Finset (Vert m)) : Prop :=
  (∀ b, Interp (degree m-1) (J b)) ∧ ∀ x, ∃ b, x ∈ J b

def Cases (L : Rows g n) (S : Set (Assignment m)) (i : Position m) (A : Finset α)
    (p : α → Vert m → Prop) (f : α → ℕ) : Prop :=
  ∀ j ∈ A, ∀ D ⊆ S, Closed D → (∀ x ∈ D, p j (atName i x)) → Solve L D (f j)

theorem inside_cases (hd : 1 ≤ degree m) (hv : Stored L ∅) (hs : Closed S)
    (i : Position m) {B : Finset (Vert m)} (hi : Interp (degree m-1) B)
    (A : Finset α) (p : α → Vert m → Prop) (f : α → ℕ)
    (h : Cases L S i A p f) :
    Solve L {x ∈ S | atName i x ∈ B ∧ ∃ j ∈ A, p j (atName i x)} (∑ j ∈ A, (f j+1)) := by
  induction A using Finset.induction_on with
  | empty => simpa using hv.free
  | @insert a A ha ih =>
    let D := {x ∈ S | atName i x ∈ B ∧ p a (atName i x)}
    have hc : Closed D := hs.restrict hd i hi (fun v => v ∈ B ∧ p a v) (fun _ h => h.1)
    have h₁ := h a (mem_insert_self a A) D (fun _ hx => hx.1) hc (fun _ hx => hx.2.2)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert ha,show f a+1+(∑ j ∈ A, (f j+1)) = f a+(∑ j ∈ A,(f j+1))+1 by omega]
    apply Solve.join _ h₁ h₂
    · rintro x ⟨hx,hb,j,hj,hp⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact .inl ⟨hx,hb,hp⟩
      exact .inr ⟨hx,hb,j,hj,hp⟩
    exact hs.restrict hd i hi (fun v => v ∈ B ∧ ∃ j ∈ insert a A, p j v) (fun _ h => h.1)

theorem choose_one (hd : 1 ≤ degree m) (hv : Stored L ∅) (hs : Closed S)
    (hJ : Halves J) (i : Position m) (A : Finset α) (p : α → Vert m → Prop)
    (f : α → ℕ) (hc : ∀ x ∈ S, ∃ j ∈ A, p j (atName i x)) (h : Cases L S i A p f) :
    Solve L S (2*(∑ j ∈ A, (f j+1))+1) := by
  have hh (b) := inside_cases hd hv hs i (hJ.1 b) A p f h
  rw [two_mul]
  apply Solve.join hs (hh false) (hh true)
  intro x hx
  obtain ⟨b,hb⟩ := hJ.2 (atName i x)
  cases b
  · exact .inl ⟨hx,hb,hc x hx⟩
  exact .inr ⟨hx,hb,hc x hx⟩

theorem fixed_price (hd : 1 ≤ degree m) (hv : Stored L ∅) (hs : Closed S)
    (hJ : Halves J) (i : Position m) (A : Finset α) (p : α → Vert m → Prop)
    (hc : ∀ x ∈ S, ∃ j ∈ A, p j (atName i x)) (h : Cases L S i A p (fun _ => k)) :
    Solve L S (2*A.card*(k+1)+1) := by
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_assoc] using
    choose_one hd hv hs hJ i A p _ hc h

end Ramsey.CellDag

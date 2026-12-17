module
public import Ramsey.FirstMoment
public import Ramsey.Window.Matching

/-! # Mass of a planted clique with no extension to a specified set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Scale



variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}

def avoids (w : Fin t → V) (x : V) (g : BitsGraph V) :=
  ¬ ∀ j, edge g (w j) x = true

theorem avoids_mass (w : Fin t → V) (hw : Injective w) (x : V) (hx : ∀ j, w j ≠ x) :
    (𝔼 g, flag (avoids w x g)) = 1 - (1/2:ℝ)^t := by
  have h := Window.Matching.cut_mass (fun _ : Unit => w) (fun _ => x) (fun _ _ => true)
    (fun _ _ _ _ he => ⟨rfl,hw he⟩) (fun _ _ _ => rfl) (fun _ j _ => hx j) univ univ
  let d : ↥(univ : Finset Unit) := ⟨(), mem_univ _⟩
  let _ : Nonempty (↥(univ : Finset Unit) × ↥(univ : Finset Unit)) := ⟨(d,d)⟩
  simpa [Window.Matching.Fits,avoids] using h

variable {α : Type}

def blocked (w : Fin t → V) (v : α → V) (g : BitsGraph V) : Prop :=
  MonoTuple g w true ∧ ∀ a, avoids w (v a) g

def inspects (w : Fin t → V) (v : α → V) : Option α → V → V → Prop
  | none, x, y => (∃ i, w i = x) ∧ (∃ j, w j = y)
  | some a, x, y => (∃ i, w i = x) ∧ v a = y ∨ v a = x ∧ (∃ j, w j = y)

def event (w : Fin t → V) (v : α → V) : Option α → BitsGraph V → Prop
  | none, g => MonoTuple g w true
  | some a, g => avoids w (v a) g

omit [Fintype V] [DecidableEq V] in
theorem at_most_one (w : Fin t → V) (v : α → V)
    (hv : Injective v) (hd : ∀ j a, w j ≠ v a)
    (a b : Option α) (x y : V) (ha : inspects w v a x y) (hb : inspects w v b x y) :
    a = b := by
  cases a <;> cases b <;> simp only [inspects] at ha hb ⊢ <;> grind

omit [Fintype V] [DecidableEq V] in
theorem local_event (w : Fin t → V) (v : α → V) (a : Option α) (g h : BitsGraph V)
    (he : ∀ x y, inspects w v a x y → g x y = h x y) :
    flag (event w v a g) = flag (event w v a h) := by
  cases a with
  | none =>
    have hh (i j) : g (w i) (w j) = h (w i) (w j) :=
      he _ _ ⟨⟨i,rfl⟩,j,rfl⟩
    simp only [event,MonoTuple,edge,hh]
  | some a =>
    have hh (j) : edge g (w j) (v a) = edge h (w j) (v a) := by
      rw [edge,edge,he _ _ (.inl ⟨⟨j,rfl⟩,rfl⟩),he _ _ (.inr ⟨rfl,j,rfl⟩)]
    simp only [event,avoids,hh]

theorem all_flags [Fintype α] (P : α → Prop) :
    flag (∀ a, P a) = ∏ a, flag (P a) := by
  simp only [flag,Fintype.prod_ite_zero,prod_const_one]
  split_ifs <;> rfl

theorem blocked_mass [Fintype α] (w : Fin t → V) (hw : Injective w)
    (v : α → V) (hv : Injective v) (hd : ∀ j a, w j ≠ v a) :
    (𝔼 g, flag (blocked w v g)) =
      ((2:ℝ)⁻¹)^t.choose 2 * (1 - (1/2:ℝ)^t)^(Fintype.card α) := by
  have he (g) : flag (blocked w v g) = ∏ a, flag (event w v a g) := by
    rw [← all_flags (fun a => event w v a g)]
    simp [Option.forall,event,blocked]
  simp_rw [he]
  rw [expect_prod_disjoint (inspects w v) (fun a g => flag (event w v a g))
    (at_most_one w v hv hd) (local_event w v),Fintype.prod_option]
  simp only [event,monoTuple_mass w hw,fun a => avoids_mass w hw (v a) (fun j => hd j a),
    prod_const,card_univ]

end Ramsey.Scale

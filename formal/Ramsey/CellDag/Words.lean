module
public import Ramsey.CellDag.Demand

/-! # Uniform words read from disjoint unordered pairs, with optional loops -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

variable {Z I : Type}

def readEdge (g : BitsGraph Z) (v : Z × Z) : Bool :=
  if v.1 = v.2 then g v.1 v.2 else edge g v.1 v.2

def addBits (a : I → Bool) : Equiv.Perm (I → Bool) where
  toFun f i := f i ^^ a i
  invFun f i := f i ^^ a i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def addTable (a : Z × Z → Bool) : Equiv.Perm (BitsGraph Z) where
  toFun g i j := a (i,j) ^^ g i j
  invFun g i j := a (i,j) ^^ g i j
  left_inv g := by funext i j; simp
  right_inv g := by funext i j; simp

theorem read_add {p : I → Z × Z} (hp : Injective p)
    (hn : ∀ i j, p j = (p i).swap → (p i).1 = (p i).2)
    (a : I → Bool) (g : BitsGraph Z) (i : I) :
    readEdge (addTable (extend p a (fun _ => false)) g) (p i) =
    (a i ^^ readEdge g (p i)) := by
  rw [readEdge,readEdge]
  by_cases e : (p i).1 = (p i).2
  · simp only [e,ite_true]
    rw [← e]
    change (extend p a (fun _ => false) ((p i).1,(p i).1) ^^ _) = _
    rw [show ((p i).1,(p i).1) = p i by exact Prod.ext rfl e,hp.extend_apply]
  have h : ¬∃ j, p j = (p i).swap := fun ⟨j,hj⟩ => e (hn i j hj)
  simp only [ite_eq_right e,edge,addTable,Equiv.coe_fn_mk,Prod.mk.eta,hp.extend_apply]
  rw [extend_apply' a _ ((p i).2,(p i).1) h]
  simp

theorem word_mean [Fintype Z] [Fintype I] {p : I → Z × Z} (hp : Injective p)
    (hn : ∀ i j, p j = (p i).swap → (p i).1 = (p i).2)
    (f : (I → Bool) → ℝ) :
    (𝔼 g : BitsGraph Z, f (readEdge g ∘ p)) = 𝔼 x, f x := by
  let A := fun (a : I → Bool) (g : BitsGraph Z) => f (fun i => a i ^^ readEdge g (p i))
  have h₁ (a) : (𝔼 g, A a g) = 𝔼 g : BitsGraph Z, f (readEdge g ∘ p) := by
    apply Fintype.expect_equiv (addTable (extend p a (fun _ => false)))
    intro g
    exact congrArg f (funext fun i => (read_add hp hn a g i).symm)
  have h₂ (g) : (𝔼 a, A a g) = 𝔼 x, f x :=
    Fintype.expect_equiv (addBits (readEdge g ∘ p)) _ _ (fun _ => rfl)
  have h := expect_comm univ univ A
  simpa only [h₁,h₂,Fintype.expect_const] using h

end Ramsey.CellDag

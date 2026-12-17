module
public import Ramsey.ExpansionEnd.Baseline

/-! # Restricting all positions to possibly different prefix subcubes -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.ExpansionEnd
open Palette Palette.Maximum Expansion BinaryRamsey

open MvPolynomial
variable {I H F : Type} [Field F] {m a b d D : ℕ}

/-- Collisions under a separate map at each position. -/
def conflicts (γ : I → Vert a → H) (F : Type) [Field F] :
    Set (MvPolynomial (I × Fin a) F) :=
  {q | ∃ i j : I, i ≠ j ∧ ∃ x y : Vert a, γ i x = γ j y ∧ q = forbid i j x y}

theorem select (e : Fin b ⊕ Fin a ≃ Fin m) (p : I → Vert b) (γ : I → Vert a → H)
    {A : Set (MvPolynomial (I × Fin m) F)}
    (hA : ∀ q ∈ A, ∃ i j : I, i ≠ j ∧ ∃ x y : Vert m, q = forbid i j x y ∧
      (pref e x = p i → pref e y = p j → γ i (suf e x) = γ j (suf e y)))
    (h : PC A D 1) : PC (conflicts γ F) D 1 := by
  apply pc_substitution (fun v => Ramsey.pin e p (some v)) (fun v => pin_leaf e p (some v)) _ h
  intro q hq
  obtain ⟨i,j,hij,x,y,rfl,he⟩ := hA q hq
  have hb (k : I) (z : Vert m) :
      bind₁ (fun v => Ramsey.pin e p (some v)) (blockIndicator (F:=F) k z) =
        if pref e z = p k then blockIndicator k (suf e z) else 0 := by
    rw [← pin_test,blockIndicator,labelTest,map_prod,map_prod]
    refine prod_congr rfl fun u _ => ?_
    cases z u <;> simp
  rw [forbid,map_mul,hb,hb]
  split_ifs with hx hy <;> try simp
  exact Or.inr ⟨i,j,hij,_,_,he hx hy,rfl⟩

theorem zero_section {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {τ : Vert a → Vert d}
    (hs : Section e τ g) (h : PC (cliqueInputs (Positions m) F g) D 1) :
    PC (conflicts (fun _ : Positions m => τ) F) D 1 := by
  let p := fun _ : Positions m => fun _ : Fin b => false
  apply select e p _ _ h
  rintro _ ⟨i,j,hij,x,y,he,rfl⟩
  refine ⟨i,j,hij,x,y,rfl,?_⟩
  intro hx hy
  apply hs.collision
  change edge g (embedLabel e p i (suf e x)) (embedLabel e p j (suf e y)) = false
  rwa [embed_eq e p hx,embed_eq e p hy]

/-- Interpret the first part of each suffix as a fixed pigeon address.
Only the remaining bits are kept as PC variables. -/
def decode (e : Fin b ⊕ Fin a ≃ Fin m) (tag : I ↪ Vert b)
    (γ : I → Vert a → Vert d) (x : Vert m) : Vert d :=
  Function.extend tag γ (fun _ _ _ => false) (pref e x) (suf e x)

theorem address_section (e : Fin b ⊕ Fin a ≃ Fin m) (tag : I ↪ Vert b)
    (γ : I → Vert a → Vert d)
    (h : PC (conflicts (fun _ : I => decode e tag γ) F) D 1) :
    PC (conflicts γ F) D 1 := by
  apply select e tag _ _ h
  rintro _ ⟨i,j,hij,x,y,he,rfl⟩
  refine ⟨i,j,hij,x,y,rfl,?_⟩
  intro hx hy
  dsimp only [decode] at he
  rwa [hx,hy,tag.injective.extend_apply,tag.injective.extend_apply] at he

end Ramsey.ExpansionEnd

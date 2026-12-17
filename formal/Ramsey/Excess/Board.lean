module
public import Ramsey.Excess.Witness
public import Ramsey.Excess.Guarding

/-! # Inserting the common guard basis -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open Ramsey.Signed
open Ramsey.Slice (Hom)
namespace Ramsey.Excess

open Guards
variable {r n h q : ℕ} {G : SimpleGraph (Vertex r n)}

def block (H : SimpleGraph (W G)) (a : Panel G → Duo h) (D : Device h q)
    (e : Sites r × Bool ≃ Fin q) :=
  glue (glue G H tie) D.G (Gate site a D e)

lemma bound_block (H : SimpleGraph (W G)) (a : Panel G → Duo h) (D : Device h q)
    (e : Sites r × Bool ≃ Fin q) {l l' : ℕ}
    (ha : Spread a (l+l'))
    (hG : ∀ R b, Hom G.Adj R b → R.card ≤ l)
    (hH : ∀ T b, Hom H.Adj T b → T.card ≤ l')
    (R : Finset (Panel G ⊕ Space h)) (b : Bool) (hr : Hom (block H a D e).Adj R b) :
    (b = true → R.card < 2*r+1+h) ∧ (b = false → R.card ≤ l+l'+5*h) := by
  have h0 : R.toLeft.card + R.toRight.card = R.card := card_toLeft_add_card_toRight
  have h1 : R.toLeft.toLeft.card + R.toLeft.toRight.card = R.toLeft.card :=
    card_toLeft_add_card_toRight
  have h2 := hG _ _ hr.left.left
  have h3 := hH _ _ hr.left.right
  constructor
  · rintro rfl
    have hm := site_omitted H (S:=R.toLeft) hr.left
    simp only [Sites,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at hm
    have he : D.G.IsClique ↑R.toRight :=
      fun _ hi _ hj hn => hr.right.positive hi hj hn
    have hh := price_extra site a D e ha R.toLeft R.toRight (by omega) he
      (fun _ hv _ hi => hr.cross hv hi)
    omega
  · rintro rfl
    have he : D.G.IsIndepSet ↑R.toRight :=
      fun _ hi _ hj hn => hr.right.negative hi hj hn
    have := D.indep _ he
    omega

abbrev CoreV (G : SimpleGraph (Vertex r n)) (h o : ℕ) :=
  (Panel G ⊕ Space h) ⊕ Fin o

def coreGraph (o : ℕ) (H : SimpleGraph (W G)) (a : Panel G → Duo h) (D : Device h q)
    (e : Sites r × Bool ≃ Fin q) : SimpleGraph (CoreV G h o) :=
    glue (block H a D e) ⊤ (fun _ _ => True)

lemma bound_core (o : ℕ) (H : SimpleGraph (W G)) (a : Panel G → Duo h) (D : Device h q)
    (e : Sites r × Bool ≃ Fin q) {l l' : ℕ}
    (ha : Spread a (l+l'))
    (hG : ∀ R b, Hom G.Adj R b → R.card ≤ l)
    (hH : ∀ T b, Hom H.Adj T b → T.card ≤ l')
    (R : Finset (CoreV G h o)) (b : Bool) (hr : Hom (coreGraph o H a D e).Adj R b) :
    (b = true → R.card < 2*r+1+h+o) ∧ (b = false → R.card ≤ l+l'+5*h+1) := by
  have h0 : R.toLeft.card + R.toRight.card = R.card := card_toLeft_add_card_toRight
  obtain ⟨ht,hf⟩ := bound_block H a D e ha hG hH R.toLeft b hr.left
  constructor
  · intro hb
    specialize ht hb
    have := card_le_univ R.toRight
    rw [Fintype.card_fin] at this
    omega
  · rintro rfl
    specialize hf rfl
    have : R.toRight.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      by_contra hn
      exact hr.right.negative hi hj hn (show (⊤ : SimpleGraph (Fin o)).Adj i j from hn)
    omega

end Ramsey.Excess

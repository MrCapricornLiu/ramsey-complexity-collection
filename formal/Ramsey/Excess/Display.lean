module
public import Ramsey.Excess.Board

/-! # Extending each defective transversal without new conflicts -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open Ramsey.Signed
open Ramsey.Slice (Hom)
namespace Ramsey.Excess

open Guards
variable {r n h q : ℕ} {G : SimpleGraph (Vertex r n)}

def Miss (G : SimpleGraph (Vertex r n)) (X Y : Side r n) : Prop :=
  ∃ i j, ¬G.Adj (left i (X i)) (right j (Y j))

structure Display {U : Type} (G : SimpleGraph (Vertex r n)) (P : SimpleGraph U) (Z : Type) where
  send : Vertex r n → U
  good : ∀ x y, G.Adj x y → P.Adj (send x) (send y)
  fill : ∀ X Y, Miss G X Y → ∃ f : Z → U,
    (∀ i j, i ≠ j → P.Adj (f i) (f j)) ∧
    (∀ i j, P.Adj (send (left i (X i))) (f j)) ∧
    ∀ i j, P.Adj (send (right i (Y i))) (f j)

def Display.comp {U V Z : Type} {P : SimpleGraph U} {Q : SimpleGraph V}
    (d : Display G P Z) (g : U → V) (hg : ∀ i j, P.Adj i j → Q.Adj (g i) (g j)) :
    Display G Q Z where
  send := g ∘ d.send
  good i j h := hg _ _ (d.good i j h)
  fill X Y h := by
    obtain ⟨f,hf,hl,hr⟩ := d.fill X Y h
    exact ⟨g ∘ f,fun i j h => hg _ _ (hf i j h),
      fun i j => hg _ _ (hl i j),fun i j => hg _ _ (hr i j)⟩

abbrev Tail (h o : ℕ) := Unit ⊕ Fin h ⊕ Fin o

def display (o : ℕ) (H : SimpleGraph (W G)) (a : Panel G → Duo h) (D : Device h q)
    (e : Sites r × Bool ≃ Fin q) :
    Display G (coreGraph o H a D e) (Tail h o) where
  send u := .inl (.inl (.inl u))
  good _ _ h := h
  fill X Y missing := by
    obtain ⟨i,j,hij⟩ := missing
    let w : W G := ⟨((i,X i),(j,Y j)),hij⟩
    obtain ⟨hl,hr⟩ := w_tie w X Y rfl rfl
    obtain ⟨u,hu,hg⟩ := interpolate site a D e (play w X Y) (play_site w X Y)
    have hw (v) : Gate site a D e (Sum.inr w) (u v) := hg (Sum.inr ()) v
    have hL (i v) : Gate site a D e (Sum.inl (left i (X i))) (u v) := by
      simpa only [play,Sum.elim_inl, Fin.addCases_left] using hg (.inl (Fin.castAdd r i)) v
    have hR (i v) : Gate site a D e (Sum.inl (right i (Y i))) (u v) := by
      simpa only [play,Sum.elim_inl, Fin.addCases_right] using hg (.inl (Fin.natAdd r i)) v
    let f : Tail h o → CoreV G h o :=
      Sum.elim (fun _ => .inl (.inl (.inr w))) (Sum.elim (fun j => .inl (.inr (u j))) Sum.inr)
    refine ⟨f,?_,?_,?_⟩
    · rintro (⟨⟩|v|v) (⟨⟩|v'|v') hn
      · exact (hn rfl).elim
      · exact hw v'
      · trivial
      · exact hw v
      · exact hu v v' fun he => hn (congrArg (fun i => Sum.inr (Sum.inl i)) he)
      · trivial
      · trivial
      · trivial
      · exact fun (he : v = v') => hn (congrArg (fun i => Sum.inr (Sum.inr i)) he)
    · rintro i (⟨⟩|v|v)
      · exact hl i
      · exact hL _ _
      · trivial
    · rintro i (⟨⟩|v|v)
      · exact hr i
      · exact hR _ _
      · trivial

end Ramsey.Excess

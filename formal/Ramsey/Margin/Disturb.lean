module
public import Ramsey.Margin.Local
public import Ramsey.Implant.NoWaste
public import Ramsey.Implant.PriceSolution

/-! # All cheapest graphs admit the same local obstruction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024
variable {m a b : ℕ} {P : Positions m → Vert b → Vert m}
    {i : Positions m} {J : Finset (Positions m)} {z : Vert b} {g h : RG m} {A : Finset (Vert b)}
open Ramsey.Scale (extenders blocked)
variable {α : Type} [Fintype α]


theorem disturb (hp : Injective (uncurry P)) (hm : m = 8*b)
    (hi : i ∉ J) (hj : J.card+1 = b/8) (a : Fin J.card)
    (w : Fin J.card → Vert m) (hw : Injective w) (v : α → Vert m) (hv : Injective v)
    (hd : ∀ j x, w j ≠ v x)
    (hw₁ : ∀ j k, w j ≠ P k z) (hw₂ : ∀ j x, w j ≠ P i x)
    (hv₁ : ∀ x k, k ∈ J → v x ≠ P k z)
    (hg : ¬RamseyBad (Fin (23*b)) g) (ho : optimal P i J z g h A) :
    ∃ u, requested P i J z u A ∧
      edgeCost g u (price P i J z g A + ((J.card.choose 2:ℝ) + (extenders w v g).card)) ∧
      (¬ RamseyBad (Positions m) u) ∧ blocked w v u := by
  let B := J.image (fun j => P j z)
  let C := univ.image w
  have hs : incident g h B := by
    intro x y he
    rcases ho.locality hp hi (card_pos.mp ((Nat.zero_le a.val).trans_lt a.isLt)) _ _ he with
      ⟨hx,_⟩|⟨hy,_⟩
    · exact .inl (mem_image.mpr hx)
    exact .inr (mem_image.mpr hy)
  have h₁ (j) : w j ∉ B := by
    intro he
    obtain ⟨k,_,hk⟩ := mem_image.mp he
    exact hw₁ _ _ hk.symm
  have h₂ (x) : v x ∉ B := by
    intro he
    obtain ⟨k,hk,he⟩ := mem_image.mp he
    exact hv₁ _ _ hk he.symm
  have heq : extenders w v h = extenders w v g := by
    apply Finset.filter_congr
    intro x _
    simp only [Scale.avoids,fun j => hs.agree (h₁ j) (h₂ x)]
  obtain ⟨u,hc,hu,hb⟩ := restrict_attack w hw a v hv hd h
  rw [heq] at hc
  have ha (k) : P k z ∉ C := by simp [C,hw₁]
  have ht (x) : P i x ∉ C := by simp [C,hw₂]
  refine ⟨u,⟨⟨ho.1.1.1,?_⟩,?_⟩,triangle ho.2 hc,avoid (B ∪ C) ?_ (hs.add hu) hg,hb⟩
  · intro j l hjl
    rw [← hu.agree (ha _) (ha _)]
    exact ho.1.1.2 j l hjl
  · intro x
    rw [← ho.1.2 x]
    simp only [common,fun k => hu.agree (ha k) (ht x)]
  have hB : B.card ≤ J.card := card_image_le
  have hC : C.card ≤ J.card := by simpa [C] using card_image_le (f:=w) (s:=univ)
  have := card_union_le B C
  omega

end Ramsey.Margin

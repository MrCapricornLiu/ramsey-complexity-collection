module
public import Ramsey.Implant.Challenge
public import Ramsey.FirstMoment

/-! # Editing at the anchors cannot create a long homogeneous set on the typical input -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

variable {m a b : ℕ}


theorem count (hb : 1024 ≤ b) (hm : m = 8*b) :
    m*(23*b)+1+m ≤ (23*b).choose 2 := by
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide),Nat.mul_sub_left_distrib,
    Nat.mul_one,hm]
  apply Nat.le_sub_of_add_le
  nlinarith

theorem small (hb : 1024 ≤ b) (hm : m = 8*b) :
    (𝔼 g : RG m, flag (RamseyBad (Fin (23*b)) g)) ≤ (1/2:ℝ)^m := by
  apply (ramsey_first (Vert m) (23*b)).trans
  rw [show Fintype.card (Vert m) = 2^m by simp [Vert],Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_mul, inv_pow, ← div_eq_mul_inv, div_pow, one_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (count hb hm)
  rwa [pow_add,pow_add,pow_one,mul_comm _ (2:ℝ)] at h

theorem avoid {V : Type} {k n : ℕ} {g h : BitsGraph V} (D : Finset V)
    (hd : n+D.card ≤ k)
    (hs : ∀ x y, edge g x y ≠ edge h x y → x ∈ D ∨ y ∈ D)
    (hg : ¬RamseyBad (Fin n) g) : ¬RamseyBad (Fin k) h := by
  rintro ⟨x,y,hinj,ht⟩
  let E := univ.filter (fun j => x j ∈ D)
  have he : E.card ≤ D.card :=
    card_le_card_of_injOn x (fun _ hj => (mem_filter.mp hj).2) hinj.injOn
  let B := univ \ E
  have hb : n ≤ B.card := by
    rw [show B = univ \ E from rfl,card_sdiff_of_subset (subset_univ E),card_univ,Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α:=Fin n) (β:=↥B) (by simpa)
  have hne (j) : x (f j) ∉ D := fun h' => (mem_sdiff.mp (f j).2).2
    (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have hi : Injective (fun j => (f j).val) := Subtype.val_injective.comp f.injective
  apply hg
  refine ⟨fun j => x (f j),y,hinj.comp hi,?_⟩
  intro i j hij
  rw [← ht _ _ (hi.ne hij)]
  exact by_contra fun h' => (hs _ _ h').elim (hne i) (hne j)

theorem preserved (hm : m = 8*b) (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a)
    (i : Positions m) (J : Finset (Positions m)) (hj : J.card+1 = b/8) (z : Vert b)
    {g h : RG m}
    (hs : ∀ x y, edge g x y ≠ edge h x y → CanEdit (embedLabel e p) i J z x y)
    (hg : ¬ RamseyBad (Fin (23*b)) g) : ¬RamseyBad (Positions m) h := by
  let D := J.image (fun j => embedLabel e p j z)
  have hd : D.card ≤ J.card := card_image_le
  refine avoid D (by omega) ?_ hg
  intro x y he
  rcases hs _ _ he with ⟨hx,_⟩|⟨hy,_⟩
  · exact .inl (mem_image.mpr hx)
  · exact .inr (mem_image.mpr hy)

end Ramsey.Implant

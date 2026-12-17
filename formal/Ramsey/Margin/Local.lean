module
public import Ramsey.Margin.Challenge
public import Ramsey.Scale.OneBit
public import Ramsey.Implant.Ramsey

/-! # Confine the attack to edges incident with a second tuple -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin

open Ramsey.Implant
set_option synthInstance.maxSize 1024
open Ramsey.Scale (extenders blocked block_one)
variable {m t : ℕ} {g h h' : RG m} {α : Type} [Fintype α]


def incident (g h : RG m) (B : Finset (Vert m)) :=
  ∀ x y, edge g x y ≠ edge h x y → x ∈ B ∨ y ∈ B

theorem incident.agree {B : Finset (Vert m)} (hs : incident g h B)
    {x y} (hx : x ∉ B) (hy : y ∉ B) : edge g x y = edge h x y :=
  by_contra fun hn => (hs _ _ hn).elim hx hy

theorem incident.add {B C : Finset (Vert m)} (hs : incident g h B)
    (ht : incident h h' C) : incident g h' (B ∪ C) := by
  intro x y hn
  by_contra! he
  simp only [mem_union,not_or] at he
  exact hn ((hs.agree he.1.1 he.2.1).trans (ht.agree he.1.2 he.2.2))

theorem triangle {c d : ℝ} (hg : edgeCost g h c) (hh : edgeCost h h' d) :
    edgeCost g h' (c+d) := by
  obtain ⟨D,hD,h₁⟩ := hg
  obtain ⟨E,hE,h₂⟩ := hh
  refine ⟨D ∪ E,?_,?_⟩
  · exact le_trans (show ((D ∪ E).card:ℝ) ≤ D.card+E.card by exact_mod_cast card_union_le D E)
      (add_le_add hD hE)
  intro x y hn
  by_cases he : edge g x y = edge h x y
  · rw [he] at hn
    exact (h₂ _ _ hn).imp (mem_union_right _) (mem_union_right _)
  exact (h₁ _ _ he).imp (mem_union_left _) (mem_union_left _)

theorem restrict_attack (w : Fin t → Vert m) (hw : Injective w) (a : Fin t)
    (v : α → Vert m) (hv : Injective v) (hd : ∀ j u, w j ≠ v u) (g : RG m) :
    ∃ h : RG m, edgeCost g h ((t.choose 2:ℝ) + (extenders w v g).card) ∧
      incident g h (univ.image w) ∧ blocked w v h := by
  obtain ⟨h,D,hD,he,hb⟩ := block_one w hw a v hv hd g
  let B := univ.image w
  let k := fun x y => if x ∈ B ∨ y ∈ B then h x y else g x y
  have hk (x y) : edge k x y = if x ∈ B ∨ y ∈ B then edge h x y else edge g x y := by
    by_cases ht : x ∈ B ∨ y ∈ B
    · simp only [k,edge,ite_eq_left ht,ite_eq_left ht.symm]
    simp only [k,edge,ite_eq_right ht,ite_eq_right (mt or_comm.mp ht)]
  have hm (j) (y) : edge k (w j) y = edge h (w j) y :=
    (hk _ _).trans (ite_eq_left (.inl (mem_image_of_mem w (mem_univ _))))
  refine ⟨k,⟨D,by exact_mod_cast hD,?_⟩,?_,⟨hw,?_⟩,?_⟩
  · intro x y hn
    rw [hk] at hn
    split at hn
    · by_cases hxy : g x y = h x y
      · exact .inr (he _ _ (fun hyx => hn (by rw [edge,edge,hxy,hyx])))
      exact .inl (he _ _ hxy)
    contradiction
  · intro x y hn
    rw [hk] at hn
    exact by_contra fun h' => hn (ite_eq_right h').symm
  · intro j l hjl
    rw [hm]
    exact hb.1.2 j l hjl
  intro u hu
  exact hb.2 u fun j => (hm j _).symm.trans (hu j)

end Ramsey.Margin

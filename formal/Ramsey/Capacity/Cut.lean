module
public import Ramsey.Capacity.Combine

/-! # Bit cuts on a finite set of weighted labels -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m n K : ℕ} {F α : Type} [Field F]
variable {A : Prem m F}

/-- The smaller branch of a nonconstant bit, with the literal oriented
towards the smaller branch. -/
theorem cut (T : Finset α) (u : α → Vert n)
    (hne : ¬ ∀ a ∈ T, ∀ b ∈ T, u a = u b) :
    ∃ (r : Fin n) (v : Bool),
      0 < (T.filter fun a => u a r = v).card ∧
      2 * (T.filter fun a => u a r = v).card ≤ T.card := by
  push Not at hne
  obtain ⟨a,ha,b,hb,hab⟩ := hne
  obtain ⟨r,hr⟩ : ∃ r, u a r ≠ u b r := by
    by_contra! h
    exact hab (funext h)
  have h : (T.filter fun w => u w r = u a r).card +
      (T.filter fun w => u w r = u b r).card = T.card := by
    have he (w : α) : (¬ u w r = u a r) ↔ u w r = u b r := by
      cases ex : u a r <;> cases ey : u b r <;> cases u w r <;> simp_all
    simpa only [he] using card_filter_add_card_filter_not (s:=T) (fun w => u w r = u a r)
  by_cases hs : 2 * (T.filter fun w => u w r = u a r).card ≤ T.card
  · exact ⟨r, u a r, card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,rfl⟩⟩, hs⟩
  · exact ⟨r, u b r, card_pos.mpr ⟨b, mem_filter.mpr ⟨hb,rfl⟩⟩, by omega⟩

def domain (slot : Vert m → α) (T : Finset α) : Set (Vert m) :=
  {x | slot x ∈ T}

/-- Sum capacities up a possibly unbalanced coordinate tree. -/
theorem cutCap (T : Finset α) (slot : Vert m → α) (u : α → Vert n) (ix : Fin n → Fin m)
    (hx : ∀ x, slot x ∈ T → u (slot x) = headBits ix x)
    (hk : 2*m ≤ K)
    (leaf : ∀ U ⊆ T, (∀ a ∈ U, ∀ b ∈ U, u a = u b) →
      Cap A (domain slot U) U.card (K + 2*U.card)) :
    Cap A (domain slot T) T.card (K + 2*T.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : ∀ a ∈ T, ∀ b ∈ T, u a = u b
    · exact leaf T Subset.rfl he
    obtain ⟨r,v,hp,hh⟩ := cut T u he
    let P := T.filter fun a => u a r = v
    let Q := T.filter fun a => ¬ u a r = v
    change 0 < P.card at hp
    change 2 * P.card ≤ T.card at hh
    have hsum : P.card + Q.card = T.card :=
      card_filter_add_card_filter_not (s:=T) (fun a => u a r = v)
    have hP : P ⊂ T := ⟨filter_subset _ _,fun h => by have := card_le_card h; omega⟩
    have hQ : Q ⊂ T := ⟨filter_subset _ _,fun h => by have := card_le_card h; omega⟩
    have child (U : Finset α) (hu : U ⊂ T) :
        Cap A (domain slot U) U.card (K + 2*U.card) :=
      ih U hu (fun x h => hx x (hu.1 h)) (fun _ h => leaf _ (h.trans hu.1))
    have left := (child P hP).relax (le_refl _) (show K + 2*P.card ≤ K + 2*Q.card by omega)
    have right := child Q hQ
    have t : ∀ x ∈ domain slot T, x ∉ domain slot Q →
        ∃ f : Vert m → F, Local f 1 ∧ f x ≠ 0 ∧
          ∀ y ∈ domain slot T, f y ≠ 0 → y ∈ domain slot P := by
      intro x hxt hxq
      have ex : u (slot x) r = v := by_contra fun h => hxq (mem_filter.mpr ⟨hxt,h⟩)
      rw [hx x hxt] at ex
      refine ⟨_,local_lit F (ix r) v,?_,?_⟩
      · change x (ix r) = v at ex
        simp [ex]
      intro y hyt hy
      refine mem_filter.mpr ⟨hyt,?_⟩
      rw [hx y hyt]
      change y (ix r) = v
      by_contra hn
      simp [hn] at hy
    exact (join left right (by omega) t).relax hsum.le (by omega)

end Ramsey.Capacity

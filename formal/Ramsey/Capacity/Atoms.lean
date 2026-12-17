module
public import Ramsey.Capacity.Testing

/-! # Light atoms with arbitrary tests on their labels -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m n k H : ℕ} {α β F : Type} [Field F]
variable {slot : Vert m → α} {T : Finset α}

def Thin [DecidableEq β] (T : Finset α) (u : α → β) (H : ℕ) : Prop :=
  ∀ a, (T.filter fun x => u x = a).card ≤ H

theorem Thin.mono [DecidableEq β] {u : α → β} {U : Finset α} {G : ℕ}
    (h : Thin T u H) (ht : U ⊆ T) (hg : H ≤ G) : Thin U u G :=
  fun a => (card_le_card (filter_subset_filter _ ht)).trans ((h a).trans hg)

/-- Refine until each part weighs at most H. Each left-hand turn halves
the weight and right-hand turns cost nothing in a one-sided test. -/
theorem atoms [DecidableEq α] (A : Prem m F) (T : Finset α) (u : α → Vert n)
    (ix : Fin n → Fin m) (hx : ∀ x, slot x ∈ T → u (slot x) = headBits ix x)
    (h : Thin T u H) (hk : T.card ≤ 2^k * H) :
    ∃ tag : α → α, (∀ x ∈ T, tag x ∈ T) ∧ Thin T tag H ∧
      ∀ ω : α → Bool, Test A slot T (ω ∘ tag) k := by
  induction T using Finset.strongInductionOn generalizing k with
  | _ T ih =>
    by_cases hs : T.card ≤ H
    · by_cases he : T.Nonempty
      · obtain ⟨x,hx⟩ := he
        exact ⟨fun _ => x,fun _ _ => hx,fun _ => (card_filter_le _ _).trans hs,
          fun ω => Test.const (ω x) (fun _ _ => rfl)⟩
      have ht := not_nonempty_iff_eq_empty.mp he
      subst T
      exact ⟨id,fun _ h => h,fun _ => (card_filter_le _ _).trans hs,
        fun _ => Test.const false (by simp)⟩
    have hn : ¬ ∀ a ∈ T, ∀ b ∈ T, u a = u b := by
      intro he
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
      have eq : T.filter (fun a => u a = u x) = T :=
        filter_true_of_mem fun a ha => he a ha x hx
      exact hs (by simpa only [eq] using h (u x))
    cases k with
    | zero => exact (hs (by simpa using hk)).elim
    | succ k =>
      obtain ⟨r,v,hp,hh⟩ := cut T u hn
      let P := T.filter fun a => u a r = v
      let Q := T.filter fun a => ¬ u a r = v
      change 0 < P.card at hp
      change 2 * P.card ≤ T.card at hh
      have sum : P.card + Q.card = T.card := card_filter_add_card_filter_not (s:=T) _
      have hp' : P ⊂ T := ⟨filter_subset _ _,fun g => by have := card_le_card g; omega⟩
      have hq' : Q ⊂ T := ⟨filter_subset _ _,fun g => by have := card_le_card g; omega⟩
      have small : P.card ≤ 2^k * H := by
        rw [pow_succ',mul_assoc] at hk
        omega
      obtain ⟨f,hf,lf,tf⟩ := ih P hp' (fun x hx' => hx x (hp'.1 hx'))
        (h.mono hp'.1 le_rfl) small
      obtain ⟨g,hg,lg,tg⟩ := ih Q hq' (fun x hx' => hx x (hq'.1 hx'))
        (h.mono hq'.1 le_rfl) ((card_le_card hq'.1).trans hk)
      let tag (x : α) := if u x r = v then f x else g x
      have fl (x : α) (hx : x ∈ P) : tag x = f x := ite_eq_left (mem_filter.mp hx).2
      have gr (x : α) (hx : x ∈ Q) : tag x = g x := ite_eq_right (mem_filter.mp hx).2
      have away (x : α) (hp : x ∈ P) (hq : x ∈ Q) : False :=
        (mem_filter.mp hq).2 (mem_filter.mp hp).2
      have side (x : α) (hx : x ∈ T) : x ∈ P ∨ x ∈ Q := by
        by_cases g : u x r = v
        · exact Or.inl (mem_filter.mpr ⟨hx,g⟩)
        exact Or.inr (mem_filter.mpr ⟨hx,g⟩)
      refine ⟨tag,?_,?_,?_⟩
      · intro x hxt
        rcases side _ hxt with g|g
        · rw [fl _ g]
          exact hp'.1 (hf _ g)
        rw [gr _ g]
        exact hq'.1 (hg _ g)
      · intro a
        by_cases ha : a ∈ P
        · refine (card_le_card ?_).trans (lf a)
          intro x he
          obtain ⟨hxt,e⟩ := mem_filter.mp he
          rcases side _ hxt with b|b
          · exact mem_filter.mpr ⟨b,(fl _ b).symm.trans e⟩
          exact (away a ha (((gr _ b).symm.trans e) ▸ hg _ b)).elim
        refine (card_le_card ?_).trans (lg a)
        intro x he
        obtain ⟨hxt,e⟩ := mem_filter.mp he
        rcases side _ hxt with b|b
        · exact (ha (((fl _ b).symm.trans e) ▸ hf _ b)).elim
        exact mem_filter.mpr ⟨b,(gr _ b).symm.trans e⟩
      · intro ω
        exact Test.split u ix hx r v
          ((tf ω).congr fun _ b => congrArg ω (fl _ b).symm)
          ((tg ω).congr fun _ b => congrArg ω (gr _ b).symm)

end Ramsey.Capacity

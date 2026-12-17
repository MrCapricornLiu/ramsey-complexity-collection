module
public import Mathlib

@[expose] public section

/-! # Avoiding sparse forbidden pairs

Count total assignments even when only some coordinates are constrained.
Each additional coordinate retains at least half of the assignments.
-/

noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Core

variable {I V R : Type}

/-- Swapping one coordinate with an extra value gives an injection. -/
private theorem swap_bound [Fintype V] (b : I) (F G : Finset (I → V)) (W : Finset V)
    (h : ∀ f ∈ F, f b ∈ W ∧ ∀ x, Function.update f b x ∈ G) :
    F.card * Fintype.card V ≤ G.card * W.card := by
  let swap : (I → V) × V → (I → V) × V := fun p => (Function.update p.1 b p.2, p.1 b)
  have hinv : Function.Involutive swap := by
    rintro ⟨f, x⟩
    simp [swap]
  rw [← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn swap ?_ hinv.injective.injOn
  rintro ⟨f, x⟩ hfx
  have hf := h f (mem_product.mp hfx).1
  exact mem_product.mpr ⟨hf.2 x, hf.1⟩

/-- Sum the two-coordinate losses over all incident forbidden pairs. -/
private theorem incident_bound {X : Type} [DecidableEq X] (L : Finset R) (E : R → Finset X)
    (N M : ℕ) (hN : 0 < N) (hL : 8 * L.card ≤ N)
    (hE : ∀ r ∈ L, (E r).card * N ≤ 2 * M) :
    4 * (L.biUnion E).card ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ hN
  calc
    _ ≤ 4 * (∑ r ∈ L, (E r).card) * N :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 card_biUnion_le)
    _ = 4 * ∑ r ∈ L, (E r).card * N := by rw [mul_assoc, sum_mul]
    _ ≤ 4 * ∑ _r ∈ L, 2 * M := Nat.mul_le_mul_left 4 (sum_le_sum hE)
    _ = M * (8 * L.card) := by
      rw [sum_const, smul_eq_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ hL

section
variable [Fintype I] [Fintype V] [Fintype R] (i j : R → I) (u v : R → V) (A : I → V → Prop)

private def good (T : Finset I) : Finset (I → V) :=
  univ.filter fun f => (∀ b ∈ T, A b (f b)) ∧
    ∀ r, i r ∈ T → j r ∈ T → f (i r) = u r → f (j r) ≠ v r

private theorem good_update {T U : Finset I} {b : I} {f : I → V}
    (hUT : U ⊆ T) (hb : b ∉ U) (hf : f ∈ good i j u v A T) (x : V) :
    Function.update f b x ∈ good i j u v A U := by
  obtain ⟨hA, hR⟩ := (mem_filter.mp hf).2
  have heq (a : I) (ha : a ∈ U) : Function.update f b x a = f a :=
    Function.update_of_ne (ne_of_mem_of_not_mem ha hb) _ _
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro a ha
    rw [heq a ha]
    exact hA a (hUT ha)
  · intro r hi hj
    rw [heq _ hi, heq _ hj]
    exact hR r (hUT hi) (hUT hj)

/-- Free the new coordinate, then the other endpoint of a forbidden pair. -/
private theorem two_values (T : Finset I) (b c : I) (hb : b ∉ T) (hbc : b ≠ c)
    (x y : V) (E : Finset (I → V))
    (hE : ∀ f ∈ E, f ∈ good i j u v A T ∧ f b = x ∧ f c = y) :
    E.card * (Fintype.card V)^2 ≤ (good i j u v A (T.erase c)).card := by
  let H := (good i j u v A T).filter fun f => f c = y
  have h₁ := swap_bound b E H {x} (by
    intro f hf
    obtain ⟨hg, hx, hy⟩ := hE f hf
    refine ⟨mem_singleton.mpr hx, fun z => mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact good_update i j u v A (Subset.rfl) hb hg z
    · rw [Function.update_of_ne hbc.symm, hy])
  have h₂ := swap_bound c H (good i j u v A (T.erase c)) {y} (by
    intro f hf
    obtain ⟨hg, hy⟩ := mem_filter.mp hf
    exact ⟨mem_singleton.mpr hy, good_update i j u v A (erase_subset _ _) (notMem_erase _ _) hg⟩)
  simp only [card_singleton, mul_one] at h₁ h₂
  rw [pow_two, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ h₁).trans h₂

/-- Unary exclusions and incident forbidden pairs each remove at most a quarter
of the assignments satisfying the constraints on `T`. -/
private theorem extend_bound [Nonempty V] (hne : ∀ r, i r ≠ j r)
    (T : Finset I) (b : I) (hb : b ∉ T)
    (hA : 4 * (univ.filter fun x => ¬ A b x).card ≤ Fintype.card V)
    (hL : 8 * (univ.filter fun r => i r = b ∨ j r = b).card ≤ (Fintype.card V)^2)
    (ih : ∀ c, (good i j u v A (T.erase c)).card ≤ 2 * (good i j u v A T).card) :
    (good i j u v A T).card ≤ 2 * (good i j u v A (insert b T)).card := by
  let G := good i j u v A
  let B := (G T).filter fun f => ¬ A b (f b)
  -- Count all incident pairs, even if their other endpoint lies outside T.
  let L := univ.filter fun r => i r = b ∨ j r = b
  let E := fun r => (G T).filter fun f => f (i r) = u r ∧ f (j r) = v r
  have hB : 4 * B.card ≤ (G T).card := by
    have h := swap_bound b B (G T) (univ.filter fun x => ¬ A b x) (by
      intro f hf
      obtain ⟨hg, ha⟩ := mem_filter.mp hf
      exact ⟨mem_filter.mpr ⟨mem_univ _, ha⟩, good_update i j u v A (Subset.rfl) hb hg⟩)
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := V))
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left 4 h).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hA
  have hE : 4 * (L.biUnion E).card ≤ (G T).card := by
    apply incident_bound L E _ _ (pow_pos Fintype.card_pos 2) hL
    intro r hr
    rcases (mem_filter.mp hr).2 with rfl | rfl
    · exact (two_values i j u v A T _ _ hb (hne r) (u r) (v r) (E r)
        (fun _ hf => mem_filter.mp hf)).trans (ih _)
    · apply LE.le.trans _ (ih (i r))
      apply two_values i j u v A T _ _ hb (hne r).symm (v r) (u r)
      intro f hf
      obtain ⟨hg, hx, hy⟩ := mem_filter.mp hf
      exact ⟨hg, hy, hx⟩
  have cover : G T ⊆ G (insert b T) ∪ (B ∪ L.biUnion E) := by
    intro f hf
    by_cases hbad : f ∈ B ∪ L.biUnion E
    · exact mem_union.mpr (.inr hbad)
    obtain ⟨ha, hp⟩ := (mem_filter.mp hf).2
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩))
    · intro a h
      rcases mem_insert.mp h with rfl | hat
      · by_contra hn
        exact hbad (mem_union.mpr (.inl (mem_filter.mpr ⟨hf, hn⟩)))
      exact ha a hat
    · intro r hi hj hfi hfj
      by_cases hinc : i r = b ∨ j r = b
      · exact hbad (mem_union.mpr (.inr (mem_biUnion.mpr
          ⟨r, mem_filter.mpr ⟨mem_univ _, hinc⟩, mem_filter.mpr ⟨hf, hfi, hfj⟩⟩)))
      exact hp r ((mem_insert.mp hi).resolve_left (fun h => hinc (.inl h)))
        ((mem_insert.mp hj).resolve_left (fun h => hinc (.inr h))) hfi hfj
  have h₁ := (card_le_card cover).trans (card_union_le _ _)
  have h₂ := card_union_le B (L.biUnion E)
  change (G T).card ≤ 2 * (G (insert b T)).card
  omega

end

/-- Suppose each coordinate in `S` excludes at most `|V| / 4` values and occurs
in at most `|V|² / 8` forbidden pairs. Some assignment satisfies all unary
constraints on `S` and avoids all forbidden pairs with both endpoints in `S`. -/
theorem light {I V R : Type} [Fintype I] [Fintype V] [Nonempty V] [Fintype R]
    (i j : R → I) (u v : R → V) (hne : ∀ r, i r ≠ j r) (S : Finset I)
    (A : I → V → Prop)
    (hA : ∀ b ∈ S, 4 * (Finset.univ.filter fun x => ¬ A b x).card ≤ Fintype.card V)
    (hL : ∀ b ∈ S, 8 * (Finset.univ.filter fun r => i r = b ∨ j r = b).card ≤
      (Fintype.card V)^2) :
    ∃ f : I → V, (∀ b ∈ S, A b (f b)) ∧
      ∀ r, i r ∈ S → j r ∈ S → f (i r) = u r → f (j r) ≠ v r := by
  let G := good i j u v A
  have aux (T : Finset I) (hT : T ⊆ S) :
      0 < (G T).card ∧ ∀ c, (G (T.erase c)).card ≤ 2 * (G T).card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have drop (c : I) : (G (T.erase c)).card ≤ 2 * (G T).card := by
        by_cases hc : c ∈ T
        · have hsub := (erase_subset c T).trans hT
          have step := extend_bound i j u v A hne (T.erase c) c (notMem_erase _ _)
            (hA c (hT hc)) (hL c (hT hc)) (ih _ (erase_ssubset hc) hsub).2
          rw [insert_erase hc] at step
          exact step
        rw [erase_eq_of_notMem hc]
        omega
      refine ⟨?_, drop⟩
      rcases T.eq_empty_or_nonempty with he | ⟨c, hc⟩
      · subst T
        exact card_pos.mpr ⟨fun _ => Classical.arbitrary V, by simp [G, good]⟩
      have hp := (ih _ (erase_ssubset hc) ((erase_subset c T).trans hT)).1
      have := drop c
      omega
  obtain ⟨f, hf⟩ := card_pos.mp (aux S (Subset.rfl)).1
  exact ⟨f, (mem_filter.mp hf).2⟩

end Ramsey.Core

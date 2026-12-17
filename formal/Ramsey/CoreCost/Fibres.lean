module
public import Ramsey.CoreCost.Weight

/-! # Bound a weighted fibre using only prefixes that have a completion -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I V : Type} {S T : Finset I} {π : I → ℕ} {i j : I}
  {W B : Table I V} {m C Z : ℝ} {q : I → V → ℝ} {x : I → V}

theorem part_first (hf : First T π i) (S : Finset I) (q : I → V → ℝ)
    (W : Table I V) (m : ℝ) (x : I → V) :
    part q W m S T π x =
    capped q W m x S i (x i) * part q W m (insert i S) (T.erase i) π x := by
  unfold part
  rw [← mul_prod_erase T _ hf.key,hf.empty]
  congr 1
  exact prod_congr rfl fun j hj => by rw [hf.drop S hj]

def Same (X : Finset (I → V)) (S : Finset I) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ i ∈ S, x i = y i

theorem capped_same {a : I → V} (h : ∀ j ∈ S, x j = a j)
    (v : V) (q : I → V → ℝ) (W : Table I V) (m : ℝ) (i : I) :
    capped q W m x S i v = capped q W m a S i v := by
  unfold capped
  congr 2
  exact prod_congr rfl fun j hj => by rw [h _ hj]

theorem one_piece (X : Finset (I → V)) (h : Same X S) (i : I) (v : V) :
    Same (X.filter fun x => x i = v) (insert i S) := by
  intro x hx y hy j hj
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  rcases mem_insert.mp hj with rfl | hj
  · exact hx'.trans hy'.symm
  exact h _ hx _ hy _ hj

theorem one_left {X : Finset (I → V)} (h : ∀ x ∈ X, ∀ y ∈ X, x = y) :
    (∑ _ ∈ X, (1:ℝ)) ≤ 1 := by
  have h' : X.card ≤ 1 := card_le_one.mpr (by intro x hx y hy; exact h x hx y hy)
  simpa using (show (X.card:ℝ) ≤ 1 from by exact_mod_cast h')

variable [Fintype V]

theorem eliminate {X : Finset (I → V)} (hq : ∀ i v, 0 ≤ q i v)
    (hW : ∀ i j u v, 0 ≤ W i j u v) (hc : 0 ≤ C)
    (hs : Same X S) (hu : ∀ i, i ∈ S ∪ T) (hπ : Set.InjOn π ↑T)
    (hn : ∀ x ∈ X, ∀ i ∈ T, Normal q W m C x (preceding S T π i) i) :
    (∑ x ∈ X, part q W m S T π x) ≤ C^T.card := by
  induction T using Finset.strongInductionOn generalizing S X with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with ht|ht
    · subst T
      simp only [part,prod_empty,card_empty,pow_zero]
      apply one_left
      intro x hx y hy
      exact funext fun i => hs x hx y hy i (by simpa using hu i)
    rcases X.eq_empty_or_nonempty with he|he
    · subst X; rw [sum_empty]; positivity
    obtain ⟨a,ha⟩ := he
    obtain ⟨i,hf⟩ := first_of hπ ht
    have hstep : ∀ v : V,
        (∑ x ∈ X with x i = v, part q W m S T π x) ≤
        capped q W m a S i v * C^(T.erase i).card := by
      intro v
      have hrec := ih _ (erase_ssubset hf.key) (one_piece X hs i v)
        (by
          intro j
          specialize hu j
          simp only [mem_union,mem_insert,mem_erase] at *
          by_cases hj : j = i <;> tauto)
        (hπ.mono (coe_subset.mpr (erase_subset _ _)))
        (fun x hx j hj => by
          rw [← hf.drop S hj]
          exact hn x (mem_filter.mp hx).1 j (mem_of_mem_erase hj))
      apply le_trans _ (mul_le_mul_of_nonneg_left hrec (cap_pos hq hW _ _ _ _ _))
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      rw [part_first hf,hx',capped_same (hs x hx a ha)]
    rw [← sum_fiberwise X (fun x => x i)]
    apply (sum_le_sum (fun v _ => hstep v)).trans
    rw [← sum_mul]
    have hm := hn a ha i hf.key
    rw [hf.empty] at hm
    have he : T.card = (T.erase i).card + 1 := (card_erase_add_one hf.key).symm
    rw [he,pow_succ']
    exact mul_le_mul_of_nonneg_right hm (by positivity)

end Ramsey.CoreCost

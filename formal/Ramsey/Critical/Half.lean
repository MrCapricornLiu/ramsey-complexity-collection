module
public import Ramsey.Critical.Price

/-! # Strict halving

A nonempty set of points with a nonzero evaluation at each point
admits a linear test passing strictly more than half the points.
The all-zero test supplies the strictness in the averaging argument.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}

variable [Fintype σ] {I : Space σ}

theorem half (S : Finset (Point σ)) (hs : S.Nonempty)
    (hc : ∀ x ∈ S, ∃ f ∈ I, f x ≠ 0) :
    ∃ f ∈ I, 2 * (S.filter fun x => f x = 0).card < S.card := by
  let z (f : I) (x : Point σ) := if f.val x = 0 then 1 else (0 : ℕ)
  have h (x) (hx : x ∈ S) : 2 * (∑ f : I, z f x) = Fintype.card I := by
    obtain ⟨g,hg,hx'⟩ := hc x hx
    let e : I ≃ I := Equiv.addRight ⟨g,hg⟩
    have he (f : I) : z f x + z (e f) x = 1 := by
      change (if f.val x = 0 then 1 else 0) + (if f.val x + g x = 0 then 1 else 0) = (1:ℕ)
      exact (show ∀ a b : K, b ≠ 0 →
        (if a = 0 then 1 else 0) + (if a+b=0 then 1 else 0) = (1:ℕ) by decide) _ _ hx'
    calc
      _ = (∑ f : I, z f x) + ∑ f : I, z (e f) x := by
        rw [two_mul,Equiv.sum_comp e (fun f => z f x)]
      _ = _ := by rw [← sum_add_distrib]; simp [he]
  have he : ∑ f : I, 2 * (∑ x ∈ S, z f x) = ∑ _f : I, S.card := by
    rw [← mul_sum,sum_comm,mul_sum]
    rw [sum_congr rfl h]
    simp [mul_comm]
  have he' (f : I) : ∑ x ∈ S, z f x = (S.filter fun x => f.val x = 0).card := by
    simp [z]
  by_contra! no
  refine (ne_of_lt (sum_lt_sum (s:=univ) (f:=fun _f : I => S.card)
    (g:=fun f => 2 * ∑ x ∈ S, z f x) ?_ ?_)) he.symm
  · intro f _
    rw [he']
    exact no f.val f.property
  · refine ⟨0,mem_univ _,?_⟩
    have hp := card_pos.mpr hs
    simpa [z] using (show S.card < 2*S.card by omega)

theorem few (S : Finset (Point σ)) (hc : ∀ x ∈ S, ∃ f ∈ I, f x ≠ 0)
    (k : ℕ) (hk : S.card + 1 < 2^(k+1)) :
    ∃ T : Finset (Func σ), T.card ≤ k ∧ (∀ f ∈ T, f ∈ I) ∧
      ∀ x ∈ S, ∃ f ∈ T, f x ≠ 0 := by
  induction k generalizing S with
  | zero =>
    change S.card + 1 < 2 at hk
    have h0 : S = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅,by simp [h0]⟩
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅,by simp⟩
    obtain ⟨p,hp,he⟩ := half S hs hc
    rw [pow_succ _ (k+1)] at hk
    obtain ⟨T,ht,hT,h⟩ := ih (S.filter fun x => p x = 0)
      (fun x hx => hc x (mem_filter.mp hx).1) (by omega)
    refine ⟨insert p T,(card_insert_le _ _).trans (by omega),by simpa [hp] using hT,?_⟩
    intro x hx
    by_cases e : p x = 0
    · obtain ⟨q,hq,heq⟩ := h x (mem_filter.mpr ⟨hx,e⟩)
      exact ⟨q,mem_insert_of_mem hq,heq⟩
    exact ⟨p,mem_insert_self _ _,e⟩

theorem whole (hc : ∀ x, ∃ f ∈ I, f x ≠ 0) :
    ∃ T : Finset (Func σ), Tests T I ∧ T.card/2 ≤ Fintype.card σ/2 := by
  have h : (univ : Finset (Point σ)).card = 2^Fintype.card σ := by simp [Point]
  let m := Fintype.card σ
  have hle : 2^m ≤ (2:ℕ)^max 1 m := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hp : (2:ℕ)^1 ≤ 2^max 1 m := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  obtain ⟨T,ht,hT,hc⟩ := few univ (fun x _ => hc x) (max 1 m)
    (by rw [h,pow_succ]; change 2^m+1 < 2^max 1 m*2; norm_num at hp; omega)
  exact ⟨T,⟨hT,fun x => hc x (mem_univ _)⟩,by change T.card/2 ≤ m/2; omega⟩

end Ramsey.Critical

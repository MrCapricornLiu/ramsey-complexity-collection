module
public import Ramsey.Local.Color
public import Ramsey.Local.Weight
public import Ramsey.Local.Tail
public import Ramsey.Robust

@[expose] public section

/-! # Algebraic immunity of random adjacency matrices under every labeling -/

noncomputable section
open scoped Classical BigOperators
open Finset BinaryRamsey
namespace Ramsey.Local

variable {m r : ℕ}

private theorem union_factor {a b : ℕ} {u : ℕ} (h : u ≤ 2^b) :
    (u:ℝ) * (1/2:ℝ)^(a+b) ≤ (1/2:ℝ)^a := by
  have hc : (u:ℝ) ≤ 2^b := by exact_mod_cast h
  rw [pow_add, mul_left_comm, one_div, inv_pow, inv_pow, ← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hc)

private theorem pair_card (m : ℕ) : Fintype.card (Pair m) = 2*m := by
  simp [Pair,two_mul]

private def perWeight (m : ℕ) := m * 2^m + m + (2*m + 1)

private theorem weight_event (w : ℕ) (hm : 1 ≤ m) (hr : r ≤ m)
    (ht : (m:ℝ)*Real.log (8*(2*(m:ℝ)+1)) ≤ ((m:ℝ)-r)^2)
    (hd : 16*(m+1) ≤ 2^(m-r)) :
    (𝔼 g : RG m, flag (∃ f : Words (Pair m) r w, f.val ≠ 0 ∧
      ∃ c, ∀ z, f.val z ≠ 0 → Bad g c z)) ≤ (1/2:ℝ)^(perWeight m) := by
  let C := Bool × Words (Pair m) r w
  let b := 1 + (2*m + w/8)
  have hc : Fintype.card C ≤ 2^b := by
    rw [Fintype.card_prod,Fintype.card_bool,show 2^b = 2 * 2^(2*m+w/8) from by
      rw [show b = 1+(2*m+w/8) from rfl,pow_add,pow_one]]
    refine Nat.mul_le_mul_left _ ?_
    have hh := weight_count (β:=Pair m) r w (by rw [pair_card]; exact ball_small hm hr ht)
    rw [pair_card] at hh
    exact hh
  refine le_trans ?_ (union_factor (a:=perWeight m) hc)
  apply flag_union_bound _ (fun p : C => fun g : RG m =>
    p.2.val ≠ 0 ∧ ∀ z, p.2.val z ≠ 0 → Bad g p.1 z)
  · rintro g ⟨f,hf,c,hc⟩
    exact ⟨(c,f),hf,hc⟩
  · rintro ⟨c,f⟩
    by_cases hf : f.val = 0
    · apply expect_le univ_nonempty
      intro g _
      simpa only [hf,ne_eq,not_true_eq_false,false_and,flag,ite_false] using
        (show (0:ℝ) ≤ (1/2:ℝ)^(perWeight m + b) by positivity)
    have hd' : 2^(Fintype.card (Pair m)-r) ≤ w := by
      apply le_trans (rm_distance f.property.1 hf)
      apply le_trans _ f.property.2.le
      apply le_of_eq
      congr 1
      exact Subsingleton.elim _ _
    rw [pair_card,show 2*m-r = (m-r)+m by omega,pow_add] at hd'
    have hlarge := (Nat.mul_le_mul_right (2^m) hd).trans hd'
    rw [show 16*(m+1)*2^m = 16*(m*2^m)+16*2^m by ring] at hlarge
    have hn : m ≤ m*2^m := Nat.le_mul_of_pos_right _ (by positivity)
    have hs : 2^m + 2*(perWeight m+b) ≤ Fintype.card {x // f.val x ≠ 0} := by
      rw [f.property.2]
      unfold perWeight b
      have : 0 < 2^m := by positivity
      omega
    exact (expect_le_expect fun _ _ => flag_mono And.right).trans (color_mass f.val c hs)

theorem rich_failure (hm : 1 ≤ m) (hr : r ≤ m)
    (ht : (m:ℝ)*Real.log (8*(2*(m:ℝ)+1)) ≤ ((m:ℝ)-r)^2)
    (hd : 16*(m+1) ≤ 2^(m-r)) :
    (𝔼 g : RG m, flag (¬Rich g r)) ≤ (1/2:ℝ)^(m * 2^m + m) := by
  have hc : Fintype.card (Fin (2^(2*m)+1)) ≤ 2^(2*m+1) := by
    rw [Fintype.card_fin,pow_succ]
    have : 0 < 2^(2*m) := by positivity
    omega
  refine le_trans ?_ (union_factor (a:=m * 2^m + m) hc)
  apply flag_union_bound _ (fun w : Fin (2^(2*m)+1) => fun g : RG m =>
    ∃ f : Words (Pair m) r w.val, f.val ≠ 0 ∧ ∃ c, ∀ z, f.val z ≠ 0 → Bad g c z)
  · intro g hg
    unfold Rich at hg
    push Not at hg
    obtain ⟨f,hf,hn,c,hc⟩ := hg
    have hb : Fintype.card {x // f x ≠ 0} ≤ 2^(2*m) := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun,Fintype.card_bool,pair_card]
    exact ⟨⟨_,Nat.lt_succ_of_le hb⟩,⟨f,hf,rfl⟩,hn,c,hc⟩
  · exact fun w => weight_event w.val hm hr ht hd

/-- The same graph event serves every shared labeling and every representation. -/
theorem rich_simultaneous (hm : 1 ≤ m) (hr : r ≤ m)
    (ht : (m:ℝ)*Real.log (8*(2*(m:ℝ)+1)) ≤ ((m:ℝ)-r)^2)
    (hd : 16*(m+1) ≤ 2^(m-r)) :
    (𝔼 G : SimpleGraph (Vert m), flag (∃ u : Equiv.Perm (Vert m),
      ∃ g : RG m, simple g = reindex u G ∧ ¬Rich g r)) ≤ (1/2:ℝ)^m := by
  have hu : Fintype.card (Equiv.Perm (Vert m)) ≤ 2^(m * 2^m) := by
    rw [Fintype.card_perm,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_mul]
    exact Nat.factorial_le_pow _
  refine le_trans ?_ (union_factor (a:=m) hu)
  apply transformed_bound (fun G => ∃ g : RG m, simple g = G ∧ ¬Rich g r) reindex
  rw [← expect_simple,Nat.add_comm m]
  refine le_trans ?_ (rich_failure hm hr ht hd)
  refine expect_le_expect fun g _ => flag_mono ?_
  rintro ⟨h,he,hb⟩
  have he' : ∀ x y, edge h x y = edge g x y := by
    intro x y
    rw [Bool.eq_iff_iff, ← simple_adj, ← simple_adj, he]
  simpa only [Rich,Bad,he'] using hb

end Ramsey.Local

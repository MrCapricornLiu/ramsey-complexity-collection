module
public import Ramsey.Unary.BlocksGoal
public import Ramsey.Unary.Joint

/-! # The first moment counts list-respecting tuples -/
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical
namespace Ramsey.Unary

variable {V : Type} [Fintype V] [LinearOrder V] {k a : ℕ} {p : ℝ}

private lemma all_true (p : ℝ) (E : Finset (V × V)) :
    ∑ g : V × V → Bool, (∏ x, if g x then p else 1-p) *
      flag (∀ x ∈ E, g x = true) = p^E.card := by
  let m (x : V × V) (b : Bool) :=
    (if b then p else 1-p) * flag (x ∈ E → b = true)
  have hm (x) : ∑ b, m x b = if x ∈ E then p else 1 := by
    by_cases h : x ∈ E <;> simp [m,flag,h]
  calc
    _ = ∑ g : V × V → Bool, ∏ x, m x (g x) := by
      refine sum_congr rfl fun g _ => ?_
      unfold m
      rw [prod_mul_distrib]
      congr 1
      by_cases ht : ∀ x ∈ E, g x = true
      · rw [flag,ite_eq_left ht]
        exact (prod_eq_one fun i _ => by rw [flag,ite_eq_left (ht i)]).symm
      · rw [flag,ite_eq_right ht]
        push Not at ht
        obtain ⟨i,hm,hn⟩ := ht
        exact (prod_eq_zero (mem_univ i) (by simp [flag,hm,hn])).symm
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : V × V => Bool) m]
      simp_rw [hm]
      rw [prod_ite_mem]
      simp

private lemma tuple_bound (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Fin k → V → Prop) (x : Fin k → V) :
    probability p (fun R => (grid R A).K univ x) ≤ p^(k.choose 2) := by
  have hi (g : V × V → Bool) (hg : (grid (Pairs.graph g) A).K univ x) :
      Injective x := fun i j h => by_contra fun hn =>
    (hg.2 _ (mem_univ i) _ (mem_univ j) hn).1 h
  by_cases hx : Injective x
  · let U := univ.image x
    have hc : (Pairs.edges U).card = k.choose 2 := by
      rw [Pairs.edges,card_product_filter_lt,card_image_of_injective _ hx,
        card_univ,Fintype.card_fin]
    rw [← hc,← all_true]
    refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun w _ => by split; exact hp; exact sub_nonneg.mpr hp')
    have he (hg : (grid (Pairs.graph g) A).K univ x) : ∀ z ∈ Pairs.edges U, g z = true := by
      rintro ⟨u,v⟩ hz
      obtain ⟨hm,hxy⟩ := mem_filter.mp hz
      obtain ⟨hu,hv⟩ := mem_product.mp hm
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj',rfl⟩ := mem_image.mp hv
      change x i < x j at hxy
      simpa [min_eq_left hxy.le,max_eq_right hxy.le] using
        (hg.2 i hi' j hj' (fun h => hxy.ne (congrArg x h))).2
    change flag ((grid (Pairs.graph g) A).K univ x) ≤ flag _
    unfold flag
    split_ifs <;> first | norm_num1; done | tauto
  · have hf (g : V × V → Bool) : ¬(grid (rand (· = true) g) A).K univ x :=
      fun he => hx (hi g he)
    simpa [probability,flag,hf] using (pow_nonneg hp (k.choose 2))

theorem transversal_probability (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Fin k → V → Prop) (hA : ∀ i, (univ.filter (A i)).card = a) :
    probability p (fun R => ∃ x, (grid R A).K univ x) ≤ (a:ℝ)^k * p^(k.choose 2) := by
  let L := (i : Fin k) → {v // A i v}
  let : Fintype L := by unfold L; infer_instance
  have hc : Fintype.card L = a^k := by
    unfold L
    simp_rw [Fintype.card_pi,Fintype.card_subtype,hA,prod_const,card_univ,Fintype.card_fin]
  let y (f : L) (i : Fin k) := (f i).val
  calc
    _ ≤ ∑ f : L, probability p (fun R => (grid R A).K univ (y f)) := by
      unfold probability
      rw [sum_comm (s := (univ : Finset L))]
      refine sum_le_sum fun g _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun w _ => by
        split; exact hp; exact sub_nonneg.mpr hp')
      have hn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
      change flag (∃ x, (grid (Pairs.graph g) A).K univ x) ≤ _
      by_cases h : ∃ x, (grid (Pairs.graph g) A).K univ x
      · rw [flag,ite_eq_left h]
        obtain ⟨x,hx⟩ := h
        let f : L := fun i => ⟨x i,hx.1 i (mem_univ _)⟩
        apply le_trans _ (single_le_sum (f := fun t : L =>
          flag ((grid (Pairs.graph g) A).K univ (y t))) (fun _ _ => hn _) (mem_univ f))
        change (1:ℝ) ≤ flag ((grid (Pairs.graph g) A).K univ x)
        simp [flag,hx]
      · rw [flag,ite_eq_right h]
        exact sum_nonneg fun _ _ => hn _
    _ ≤ ∑ _ : L, p^(k.choose 2) := sum_le_sum fun _ _ => tuple_bound hp hp' _ _
    _ = _ := by rw [sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_pow]

end Ramsey.Unary

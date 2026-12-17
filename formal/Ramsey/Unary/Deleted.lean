module
public import Ramsey.Unary.EditGoal
public import Ramsey.Unary.Hits

/-! # Charge a lost clique to a deleted edge and a surviving one to its proof -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary.Pairs

variable {V : Type} {E Q C : Finset (Finset V)} {q k h : ℕ} {ε s : ℝ}

lemma collision_nn (Q : Finset (Finset V)) (q : ℕ) : 0 ≤ collision Q q := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  unfold flag
  split <;> norm_num

lemma collision_mono {Q' : Finset (Finset V)} (hQ : Q ⊆ Q') (q : ℕ) :
    collision Q q ≤ collision Q' q := by
  have hn (A B : Finset V) : 0 ≤ flag (q ≤ (A ∩ B).card) := by
    unfold flag
    split <;> norm_num
  refine le_trans (sum_le_sum fun A _ =>
    sum_le_sum_of_subset_of_nonneg hQ (fun B _ _ => hn A B)) ?_
  exact sum_le_sum_of_subset_of_nonneg hQ (fun A _ _ => sum_nonneg fun B _ => hn A B)

lemma double_cover (keep : Finset (Finset V)) (hk : keep ⊆ Q)
    (hl : Meets keep C q) (hd : Meets (Q \ keep) E 2) :
    (Q.card:ℝ)^2 ≤ 2*E.card * collision Q 2 + 2*C.card * collision Q q := by
  have hc := hl.bound.trans (mul_le_mul_of_nonneg_left (collision_mono hk q) (by positivity))
  have he := hd.bound.trans
    (mul_le_mul_of_nonneg_left (collision_mono sdiff_subset 2) (by positivity))
  have heq : ((Q \ keep).card:ℝ) + keep.card = Q.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hk
  rw [← heq]
  nlinarith [sq_nonneg (((Q \ keep).card:ℝ) - keep.card)]

variable [Fintype V] {R H : V → V → Prop}

lemma deleted_bound [Nonempty V] (hl : Loss ε R H) (hq : 2 ≤ q)
    (hh : 2*q-1 ≤ h) (hbad : ¬ Hard H (fun (_ : Fin k) _ => True) q s) :
    ((cliques R h).card:ℝ)^2 ≤
      2*(Fintype.card V:ℝ)^(2-ε) * collision (cliques R h) 2 +
      2*s * collision (cliques R h) q := by
  obtain ⟨sym,_,E,hE,hE',hdel⟩ := hl
  unfold Hard at hbad
  push Not at hbad
  obtain ⟨F,hF,C,hp,hs⟩ := hbad
  let Q := cliques R h
  let keep := Q.filter (complete H)
  have hk : keep ⊆ Q := filter_subset _ _
  have hc : Meets keep C q := by
    intro A ha
    obtain ⟨ha,hA⟩ := mem_filter.mp ha
    exact meets sym hq hh hp A (mem_filter.mpr ⟨(mem_filter.mp ha).1,hA⟩)
  have hd : Meets (Q \ keep) E 2 := by
    intro A ha
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
    have hr := (mem_filter.mp hm).2
    have ht : ¬ complete H A := fun h => hn (mem_filter.mpr ⟨hm,h⟩)
    unfold complete at ht
    push Not at ht
    obtain ⟨u,hu,v,hv,hn',hh'⟩ := ht
    have hmem := hdel _ _ (hr _ hu _ hv hn') hh'
    exact ⟨_,hmem,hE' _ hmem,insert_subset hu (singleton_subset_iff.mpr hv)⟩
  exact (double_cover keep hk hc hd).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by gcongr) (collision_nn ..))
    (mul_le_mul_of_nonneg_right (by gcongr) (collision_nn ..)))

end Ramsey.Unary.Pairs

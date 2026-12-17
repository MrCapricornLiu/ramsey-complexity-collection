module
public import Ramsey.Unary.Existence
public import Ramsey.Unary.Tree

/-! # An explicit degree-k search tree over all position assignments -/
@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Unary
namespace Small

variable {V F σ : Type} [Fintype V] [Field F] {k : ℕ} {R : V → V → Prop}

private lemma terms_sub (p r : MvPolynomial σ F) :
    (p-r).support.card ≤ p.support.card + r.support.card :=
  (card_le_card (support_sub _ _ _)).trans (card_union_le _ _)

private lemma terms_sum {α : Type} (T : Finset α) (p : α → MvPolynomial σ F)
    (h : ∀ x ∈ T, (p x).support.card ≤ 1) : (T.sum p).support.card ≤ T.card :=
  calc
    _ ≤ ∑ x ∈ T, (p x).support.card :=
      (card_le_card support_sum).trans card_biUnion_le
    _ ≤ ∑ _x ∈ T, 1 := sum_le_sum h
    _ = T.card := by simp

private lemma add {n m d s : ℕ} {p r : MvPolynomial (Fin k × V) F}
    (hp : Small R d s n p) (hr : Small R d s m r) (ht : (p+r).support.card ≤ s) :
    Small R d s (n+m+1) (p+r) := by
  simpa only [one_smul] using hp.linear (1:F) 1 hr (by simpa only [one_smul] using ht)

private lemma sub {n m d s : ℕ} {p r : MvPolynomial (Fin k × V) F}
    (hp : Small R d s n p) (hr : Small R d s m r) (ht : (p-r).support.card ≤ s) :
    Small R d s (n+m+1) (p-r) := by
  simpa only [one_smul,neg_smul,sub_eq_add_neg] using hp.linear (1:F) (-1) hr
    (by simpa only [one_smul,neg_smul,sub_eq_add_neg] using ht)

private lemma sum_of_small {n d s : ℕ} (i : Fin k) (hs : Fintype.card V + 1 ≤ s)
    (hd : 1 ≤ d) (T : Finset V) (p : V → MvPolynomial (Fin k × V) F)
    (ht : ∀ v, (p v).support.card ≤ 1) (hp : ∀ v, Small R d s n (p v)) :
    Small R d s (3 + T.card*(n+1)) (T.sum p) := by
  induction T using Finset.induction_on with
  | empty =>
    let r : MvPolynomial (Fin k × V) F := (∑ v : V, X (i,v)) - 1
    have hr : Small R d s 1 r :=
      .input (.row i)
        ((totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le
          (fun _ _ => by simpa using hd)) (by simp)))
        ((terms_sub _ _).trans (by
          rw [support_one,card_singleton]
          exact le_trans (Nat.add_le_add_right
            (terms_sum _ _ fun _ _ => by simp [support_X]) 1) (by simpa using hs)))
    have hz : Small R d s (1+1+1) (r-r) := hr.sub hr (by simp)
    simp only [card_empty,sum_empty,zero_mul,add_zero]
    simpa only [sub_self] using hz
  | @insert v T hv ih =>
    have htc : ((insert v T).sum p).support.card ≤ s :=
      (terms_sum _ _ fun u _ => ht u).trans ((card_le_univ _).trans (by omega))
    rw [sum_insert hv] at htc
    rw [sum_insert hv,card_insert_of_notMem hv]
    apply (add (hp v) ih htc).more
    rw [Nat.add_mul]
    omega

private def term (x : Fin k → V) (S : Finset (Fin k)) : MvPolynomial (Fin k × V) F :=
  ∏ i ∈ S, X (i,x i)

omit [Fintype V] in
private lemma term_degree (x : Fin k → V) (S : Finset (Fin k)) :
    (term (F := F) x S).totalDegree ≤ S.card := by
  apply (totalDegree_finsetProd _ _).trans
  simp

omit [Fintype V] in
private lemma term_count (x : Fin k → V) (S : Finset (Fin k)) :
    (term (F := F) x S).support.card = 1 := by
  unfold term
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [prod_insert hi,support_X_mul,card_map,ih]

private lemma mul_term {d s n : ℕ} {p : MvPolynomial (Fin k × V) F}
    (hp : Small R d s n p) (x : Fin k → V) (S : Finset (Fin k))
    (hd : p.totalDegree + S.card ≤ d) : Small R d s (n+S.card) (term x S * p) := by
  induction S using Finset.induction_on with
  | empty => simpa [term] using hp
  | insert i S hi ih =>
    have hdeg := (totalDegree_mul (term x (insert i S)) p).trans
      ((Nat.add_le_add_right (term_degree _ _) _).trans
        (le_trans (Nat.add_comm _ _).le hd))
    rw [card_insert_of_notMem hi] at hd ⊢
    have he : term (F := F) x (insert i S) * p = X (i,x i) * (term x S * p) := by
      rw [term,prod_insert hi,mul_assoc,term]
    rw [he] at hdeg ⊢
    rw [← Nat.add_assoc]
    exact (ih (by omega)).times _ hdeg

private def cost (n k t : ℕ) : ℕ := (n+k+4)*(n+1)^t

private lemma full (h : ¬ hasClique R k) (x : Fin k → V) :
    Small R k (Fintype.card V+1) (cost (Fintype.card V) k 0)
      (term (F := F) x univ) := by
  have hbad : ¬ ∀ i j, i ≠ j → R (x i) (x j) := fun h' => h ⟨x,h'⟩
  push Not at hbad
  obtain ⟨i,j,hij,hn⟩ := hbad
  have hj := mem_erase.mpr ⟨hij.symm,mem_univ j⟩
  let T := ((univ : Finset (Fin k)).erase i).erase j
  have hs : T.card + 2 = k := by
    have h1 := card_erase_add_one hj
    have h2 := card_erase_add_one (s := univ) (mem_univ i)
    rw [card_univ,Fintype.card_fin] at h2
    unfold T
    omega
  let p : MvPolynomial (Fin k × V) F := X (i,x i) * X (j,x j)
  have hp : p.totalDegree ≤ 2 := (totalDegree_mul _ _).trans (by simp)
  have hi : Small R k (Fintype.card V+1) 1 p :=
    .input (.forbidden hij hn) (by omega) (by simp [p,support_X])
  have he : term (F := F) x univ = term x T * p := by
    let f : Fin k → MvPolynomial (Fin k × V) F := fun v => X (v,x v)
    change ∏ v, f v = (∏ v ∈ T, f v) * (f i * f j)
    conv_lhs =>
      rw [← mul_prod_erase univ f (mem_univ i),← mul_prod_erase _ f hj]
    unfold T
    ring
  rw [he]
  exact (hi.mul_term x T (by omega)).more (by simp [cost]; omega)

private lemma search (h : ¬ hasClique R k) (t : ℕ) (x : Fin k → V)
    (S : Finset (Fin k)) (hs : S.card + t = k) :
    Small R k (Fintype.card V+1) (cost (Fintype.card V) k t) (term (F := F) x S) := by
  induction t generalizing x S with
  | zero =>
    have hu : S = univ := eq_univ_of_card S (by simpa using hs)
    rw [hu]
    exact full h x
  | succ t ih =>
    have hsu : S ≠ univ := by rintro rfl; simp at hs
    obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
      by_contra! hmem
      exact hsu (Finset.ext (fun i => iff_of_true (hmem i) (mem_univ _)))
    have hi' : (insert i S).card + t = k := by rw [card_insert_of_notMem hi]; omega
    let p (v : V) := term (F := F) (Function.update x i v) (insert i S)
    have hd : 1 ≤ k := by omega
    have ha := sum_of_small (R := R) i le_rfl hd univ p
      (fun v => (term_count _ _).le) (fun v => ih _ _ hi')
    let r : MvPolynomial (Fin k × V) F := (∑ v : V, X (i,v))-1
    have hr : r.totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le
        (totalDegree_finsetSum_le (fun _ _ => by simp)) (by simp))
    have hr' : Small R k (Fintype.card V+1) 1 r := by
      refine .input (.row i) (hr.trans hd) ((terms_sub _ _).trans ?_)
      rw [support_one,card_singleton]
      simpa using (terms_sum univ (fun v : V => (X (i,v) : MvPolynomial (Fin k × V) F))
        fun _ _ => by simp [support_X])
    have hu := hr'.mul_term x S (by omega)
    have hp (v : V) : p v = term x S * X (i,v) := by
      unfold p term
      rw [prod_insert hi,Function.update_self,mul_comm]
      congr 1
      exact prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    have he : (∑ v, p v) - term x S * r = term x S := by
      simp_rw [hp]
      rw [← mul_sum]
      unfold r
      ring
    have hf := ha.sub hu (by rw [he,term_count]; omega)
    rw [he,card_univ] at hf
    apply hf.more
    unfold cost
    rw [pow_succ,← Nat.mul_assoc]
    have hcap : Fintype.card V+k+4 ≤
        (Fintype.card V+k+4)*(Fintype.card V+1)^t :=
      Nat.le_mul_of_pos_right _ (by positivity)
    linarith only [hs,hcap,Nat.zero_le t]

omit [Fintype V] in
private lemma base_assignment [Nonempty V] (k : ℕ) : Nonempty (Fin k → V) :=
  ⟨fun _ => Classical.arbitrary V⟩

theorem upper : UpperGoal := by
  intro V _ _ _ F _ R o k h
  obtain ⟨x⟩ := base_assignment (V := V) k
  have hs := search (F := F) h k x ∅ (by simp)
  simp only [term,prod_empty] at hs
  obtain ⟨n,f,hd,ht⟩ := hs.sequence o
  refine ⟨n,f,hd,?_,?_⟩
  · simpa only [cost,pow_succ,← Nat.mul_assoc] using ht
  intro q
  have he : f.charged q ⊆ powersetCard q univ :=
    fun W hW => mem_powersetCard.mpr ⟨subset_univ _,(f.charged_clique hW).1⟩
  exact (card_le_card he).trans_eq (by rw [card_powersetCard,card_univ])

end Small
end Ramsey.Unary

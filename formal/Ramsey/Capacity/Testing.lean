module
public import Ramsey.Capacity.Cut

/-! # One-sided decision procedures in weighted contexts -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m n k a b K : ℕ} {α F : Type} [Field F]
variable {A : Prem m F} {slot : Vert m → α} {T : Finset α} {f g : α → Bool}

/-- Charge one unit only on the selected side of a bit cut. The
predicate Q records any other unary exclusions carried along. -/
def Test (A : Prem m F) (slot : Vert m → α) (T : Finset α) (f : α → Bool) (k : ℕ) : Prop :=
  ∀ (i : Positions m) (M : Poly m F) (D K : ℕ), 2*m ≤ K → M.totalDegree + K + k ≤ D →
    Allowed A D M i (domain slot T) →
    ∀ Q : Poly m F → Prop, Q M →
    (∀ N p : Poly m F, N.totalDegree + p.totalDegree + 2*m ≤ D → Q N → Q (N*p)) →
    (∀ (N : Poly m F) (z : Bool), Q N → N.totalDegree + K ≤ D →
      Allowed A D N i (domain slot (T.filter fun x => f x = z)) → PC A D N) → PC A D M

theorem Test.congr (h : Test A slot T f k) (e : ∀ x ∈ T, f x = g x) :
    Test A slot T g k := by
  intro i M D K hk hd hi Q hq hm t
  apply h i M D K hk hd hi Q hq hm
  intro N z hn he ha
  apply t N z hn he
  apply ha.mono
  intro x hx
  obtain ⟨hxt,hxz⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxt,(e _ hxt).symm.trans hxz⟩

theorem Test.const (z : Bool) (he : ∀ x ∈ T, f x = z) : Test A slot T f k := by
  intro i M D K hk hd hi Q hq hm t
  apply t M z hq (by omega)
  exact hi.mono fun _ hx => mem_filter.mpr ⟨hx,he _ hx⟩

theorem Test.split (u : α → Vert n) (ix : Fin n → Fin m)
    (hx : ∀ x, slot x ∈ T → u (slot x) = headBits ix x) (r : Fin n) (v : Bool)
    (left : Test A slot (T.filter fun x => u x r = v) f k)
    (right : Test A slot (T.filter fun x => ¬ u x r = v) f (k+1)) :
    Test A slot T f (k+1) := by
  intro i M D K hk hd hi Q hq hm t
  obtain ⟨p,hp⟩ := local_lit F (ix r) v i
  have he : M.totalDegree + 1 + 2*m ≤ D := by omega
  have hdp := hp.degree
  have hq' := hm M p (by omega) hq
  have aux (P : Finset α) (hs : P ⊆ T) (N : Poly m F) (z : Bool)
      (hn : Q N) (hdn : N.totalDegree + K ≤ D)
      (han : Allowed A D N i (domain slot (P.filter fun x => f x = z))) : PC A D N := by
    apply t N z hn hdn
    apply han.mono
    intro x hg
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨hs h₁,h₂⟩
  have hsmall : PC A D (M*p) := by
    refine left i (M*p) D K hk (by have := totalDegree_mul M p; omega) ?_ Q hq' hm
      (aux _ (filter_subset _ _))
    intro x h
    by_cases hs : slot x ∈ T
    · have hne : u (slot x) r ≠ v := fun e => h (mem_filter.mpr ⟨hs,e⟩)
      rw [hx x hs] at hne
      change x (ix r) ≠ v at hne
      exact hp.vanish (by simp [hne]) he
    exact hi.weight hdp he x hs
  refine right i M D K hk hd ?_ Q hq hm (aux _ (filter_subset _ _))
  intro x h
  by_cases hs : slot x ∈ T
  · have e : u (slot x) r = v := by_contra fun g => h (mem_filter.mpr ⟨hs,g⟩)
    rw [hx x hs] at e
    change x (ix r) = v at e
    exact hp.recover (by simp [e]) he hsmall
  exact hi x hs

/-- Classify just enough positions to force a child over capacity. -/
theorem Test.cap (h : Test A slot T f k) (hk : 2*m ≤ K)
    (h₀ : Cap A (domain slot (T.filter fun x => f x = false)) a K)
    (h₁ : Cap A (domain slot (T.filter fun x => f x = true)) b K) :
    Cap A (domain slot T) (a+b) (K+(a+b+1)*k) := by
  intro I hi M D hd hM
  let S := domain slot (T.filter fun x => f x = false)
  let U := domain slot (T.filter fun x => f x = true)
  have aux (P L R : Finset (Positions m))
      (hd₀ : Disjoint P L) (hd₁ : Disjoint P R)
      (hc : P.card + L.card + R.card = a+b+1)
      (N : Poly m F) (hn : N.totalDegree + (K+P.card*k) ≤ D)
      (ht : ∀ j ∈ P, Allowed A D N j (domain slot T))
      (hl : ∀ j ∈ L, Allowed A D N j S)
      (hr : ∀ j ∈ R, Allowed A D N j U) : PC A D N := by
    induction P using Finset.induction_on generalizing L R N with
    | empty =>
      rw [card_empty] at hc
      by_cases hh : a < L.card
      · exact h₀ L hh N D (by omega) hl
      exact h₁ R (by omega) N D (by omega) hr
    | @insert i P hip ih =>
      obtain ⟨hil,hpl⟩ := disjoint_insert_left.mp hd₀
      obtain ⟨hir,hpr⟩ := disjoint_insert_left.mp hd₁
      rw [card_insert_of_notMem hip] at hc hn
      rw [Nat.succ_mul] at hn
      let Q (W : Poly m F) := (∀ j ∈ P, Allowed A D W j (domain slot T)) ∧
        (∀ j ∈ L, Allowed A D W j S) ∧ (∀ j ∈ R, Allowed A D W j U)
      have hq : Q N := ⟨fun j hj => ht j (mem_insert_of_mem hj),hl,hr⟩
      refine h i N D (K+P.card*k) (by omega) (by omega) (ht i (mem_insert_self _ _)) Q hq ?_ ?_
      · rintro W p hw ⟨u,v,w⟩
        exact ⟨fun j hj => (u j hj).weight le_rfl hw, fun j hj => (v j hj).weight le_rfl hw,
          fun j hj => (w j hj).weight le_rfl hw⟩
      rintro W z ⟨u,v,w⟩ hw he
      cases z
      · refine ih (insert i L) R (disjoint_insert_right.mpr ⟨hip,hpl⟩) hpr
          (by rw [card_insert_of_notMem hil]; omega) W hw u ?_ w
        intro j hj
        rcases mem_insert.mp hj with rfl|g
        · exact he
        exact v _ g
      · refine ih L (insert i R) hpl (disjoint_insert_right.mpr ⟨hip,hpr⟩)
          (by rw [card_insert_of_notMem hir]; omega) W hw u v ?_
        intro j hj
        rcases mem_insert.mp hj with rfl|g
        · exact he
        exact w _ g
  obtain ⟨P,hP,nP⟩ := exists_subset_card_eq (show a+b+1 ≤ I.card from hi)
  exact aux P ∅ ∅ (by simp) (by simp) (by simp [nP]) M (by rwa [nP]) (fun j hj => hM j (hP hj))
    (by simp) (by simp)

end Ramsey.Capacity

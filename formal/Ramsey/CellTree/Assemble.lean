module
public import Ramsey.CellTree.Inside

/-! # A decision tree from a partition of each half-name -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellTree

open Local Tree Search BinaryRamsey MvPolynomial

variable {m d v : ℕ} {g : RG m} {Z : Type} [Fintype Z] {c : Vert m → Z}

theorem tagged (hu : Unsat (simple g)) (hsep : Separates c d)
    (hc : Interpolates v c) (hd : v+v ≤ d) (hd1 : 1 ≤ d) :
    Trees g d (2 * Fintype.card Z ^ (3*m) * Fintype.card (ClauseIndex m)) := by
  have half (S : Set (Assignment m)) (hs : ∀ x ∈ S, ∀ y ∈ S, x none = y none) :
      Tree (axioms g) d S (Fintype.card Z ^ (3*m) * Fintype.card (ClauseIndex m)) := by
    have he : (univ : Finset (Position m → Z)).card = Fintype.card Z ^ (3*m) := by
      rw [card_univ,Fintype.card_fun]
      simp [Position]
    rw [← he]
    refine refine_labels (tags_sep hsep) (fun _ _ => mem_univ _) fun T ht he' => ?_
    exact inside hu hc hd fun x hx y hy => ⟨hs _ (ht hx) _ (ht hy),he' _ hx _ hy⟩
  have tree : Tree (axioms g) d Set.univ
      (2 * Fintype.card Z ^ (3*m) * Fintype.card (ClauseIndex m)) := by
    rw [mul_assoc,two_mul]
    apply Tree.split_on (fun x => x none = true)
    · refine ⟨X none,by simpa using hd1,fun x => ?_⟩
      cases e : x none <;> simp [booleanEval,e]
    · exact half _ fun _ hx _ hy =>
        (Bool.eq_false_iff.mpr hx.2).trans (Bool.eq_false_iff.mpr hy.2).symm
    · exact half _ fun _ hx _ hy => hx.2.trans hy.2.symm
  exact ⟨tree,tree.clauseTree⟩

theorem assemble (h : CellGoal) : FiniteGoal := by
  intro m t hm ht g hu
  let l := m/2
  let r := m-l
  let a := (m-t)/4
  have hl : 1 ≤ l := by unfold l; omega
  have hr : 1 ≤ r := by unfold r l; omega
  obtain ⟨c,hc⟩ := h l a hl (by unfold a l; omega)
  obtain ⟨e,he⟩ := h r a hr (by unfold a r l; omega)
  let f : Fin l ⊕ Fin r ≃ Fin m := finSumFinEquiv.trans (finCongr (by unfold l r; omega))
  let p : Fin l → Fin m := fun i => f (.inl i)
  let q : Fin r → Fin m := fun j => f (.inr j)
  have hpq (y x : Vert m) (hy : y ∘ p = x ∘ p) (hx : y ∘ q = x ∘ q) : y = x := by
    funext i
    obtain ⟨i,rfl⟩ := f.surjective i
    cases i with
    | inl j => exact congrFun hy j
    | inr j => exact congrFun hx j
  have hs : Separates (both p q c e) (m-t) :=
    both_sep p q c e (by rw [Fintype.card_fin]; unfold l; omega)
      (by rw [Fintype.card_fin]; unfold r l; omega)
  have hboth : Interpolates (a+a) (both p q c e) := by
    apply combine hpq
    · intro x
      obtain ⟨w,hw,hw'⟩ := hc x
      refine ⟨w,hw,fun y hy => ?_⟩
      rw [hw' _ hy]
      by_cases hxy : y = x <;> simp [hxy]
    · intro x
      obtain ⟨w,hw,hw'⟩ := he x
      refine ⟨w,hw,fun y hy => ?_⟩
      rw [hw' _ hy]
      by_cases hxy : y = x <;> simp [hxy]
  have hv := tagged hu hs hboth (by unfold a; omega) (by omega)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  exact hv

theorem limit (h : VolumeGoal) (tgt : FiniteGoal) : Goal := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C+9,?_⟩
  filter_upwards [hC,eventually_ge_atTop 4] with m hC hm
  intro t ht g hu
  obtain ⟨T,n,hn,hp⟩ := tgt _ _ hm ht g hu
  have hb : Fintype.card (ClauseIndex m) ≤ 2^(8*m) := by
    calc
      _ ≤ _ := clause_index_bound m
      _ ≤ (2^(3*m))^2 * (2^m)^2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; omega
  have hd : 2 * cells m t ^ (3*m) * Fintype.card (ClauseIndex m) ≤
      2^((C+9)*(m+t^2)) := by
    calc
      _ ≤ 2 * 2^(C*(m+t^2)) * 2^(8*m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (hC t ht)) hb
      _ = 2^(1+C*(m+t^2)+8*m) := by rw [pow_add, pow_add, pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul]; omega)
  exact ⟨T.weaken hd,n,hn.trans (Nat.mul_le_mul_left _ hd),hp⟩

end Ramsey.CellTree

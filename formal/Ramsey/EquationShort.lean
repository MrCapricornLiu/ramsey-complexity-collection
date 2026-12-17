module
public import Ramsey.ResPC
public import Ramsey.EquationPack

@[expose] public section

/-! # Short semantic refutations when clause complements fit in one equation

The initial rule permits a semantic weakening of a single input.
Choose one input as a starting point, then eliminate the others one at
a time. The resulting graph uses exactly two nodes per input except
for the first input, which costs only one node.
-/

noncomputable section
open scoped Classical
open MvPolynomial Module
namespace Ramsey

variable {σ F : Type} [Field F] {a t W : ℕ} {A : Set (MvPolynomial σ F)}

/-- The event P = 1 is the falsity set of a disjunction of at most W
Boolean-valued affine tests. Ordinary clauses are a special case. -/
def BitClause (P : MvPolynomial σ F) (W : ℕ) : Prop :=
  ∃ L : Finset (MvPolynomial σ F), L.card ≤ W ∧
    (∀ l ∈ L, l.totalDegree ≤ 1) ∧
    (∀ l ∈ L, ∀ x, booleanEval l x = 0 ∨ booleanEval l x = 1) ∧
    (∀ x, booleanEval P x = 1 ↔ ∀ l ∈ L, booleanEval l x = 0)

def Encoded (P : MvPolynomial σ F) (a : ℕ) : Prop :=
  ∃ (L : Finset (MvPolynomial σ F)) (Q : MvPolynomial σ F),
    (∀ l ∈ L, l.totalDegree ≤ a) ∧ Q.totalDegree ≤ a ∧
    (∀ x, falsifies L x ↔ booleanEval P x = 1) ∧
    (∀ x, booleanEval Q x = 0 ↔ booleanEval P x = 1)

theorem BitClause.encode {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [FiniteDimensional (ZMod p) F] (ha : 1 ≤ a)
    (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    {P : MvPolynomial σ F} (h : BitClause P W) : Encoded P a := by
  obtain ⟨L,hl,hd,hb,he⟩ := h
  obtain ⟨Q,hQ,hq⟩ := pack_equation (K:=ZMod p) (p:=p) (Fact.out : p.Prime).two_le
    (fun l : L => l.val) (fun l => hd _ l.property) (fun l => hb _ l.property)
    (by rw [Fintype.card_coe]; exact hl.trans hw)
  refine ⟨L.image (fun l => 1-l), Q, ?_,hQ,?_,?_⟩
  · intro r hr
    obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hr
    exact (totalDegree_sub _ _).trans (max_le (by simp) (hd _ hl')) |>.trans ha
  · intro x
    rw [he,falsifies,Finset.forall_mem_image]
    refine forall_congr' fun l => forall_congr' fun h => ?_
    have heval : booleanEval (1-l) x = 1-booleanEval l x := by simp [booleanEval]
    rw [heval]
    rcases hb l h x with h₀ | h₁
    · simp [h₀]
    · simp [h₁]
  · intro x
    rw [hq,he]
    exact Subtype.forall

private theorem eliminate (P₀ : MvPolynomial σ F) (h₀ : P₀ ∈ A)
    (P : Fin t → MvPolynomial σ F) (hp : ∀ i, P i ∈ A)
    (hc : ∀ x, booleanEval P₀ x = 1 ∨ ∃ i, booleanEval (P i) x = 1)
    (he : ∀ i, Encoded (P i) a) :
    Nonempty (ResPC A a (t+(t+1))) := by
  unfold Encoded at he
  choose L Q hd hQ heL heQ using he
  let H (r : Fin (t+1)) :=
    (Finset.univ.filter (fun i : Fin t => r.val ≤ i.val)).image Q
  have hh (r : Fin (t+1)) (x : σ → Bool) : falsifies (H r) x ↔
      ∀ i : Fin t, r.val ≤ i.val → booleanEval (P i) x ≠ 1 := by
    simp only [falsifies,H,Finset.forall_mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,ne_eq,heQ]
  let line : Fin (t+(t+1)) → Finset (MvPolynomial σ F) := Fin.addCases L H
  refine ⟨⟨line,?_,?_,?_⟩⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [line,Fin.addCases_left] using hd i
    | right r =>
      rw [show line _ = H r from Fin.addCases_right r]
      intro q hq
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact hQ j
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [show line _ = L i from Fin.addCases_left i]
      exact .inl ⟨_,hp i,fun x => (heL i x).mp⟩
    | right r =>
      rw [show line _ = H r from Fin.addCases_right r]
      induction r using Fin.cases with
      | zero =>
        refine .inl ⟨_,h₀,fun x hx => (hc x).resolve_right ?_⟩
        rintro ⟨j,hj⟩
        exact (hh _ _).mp hx j (Nat.zero_le _) hj
      | succ r =>
        refine .inr ⟨r.castAdd (t+1),r.castSucc.natAdd t,?_,?_,?_⟩
        · simp [Fin.lt_def]
          omega
        · simp [Fin.lt_def]
        · simp only [line,Fin.addCases_left,Fin.addCases_right,heL,hh]
          intro x h
          by_cases hr : booleanEval (P r) x = 1
          · exact .inl hr
          refine .inr fun i hi => ?_
          by_cases hir : i = r
          · exact hir.symm ▸ hr
          exact h i (by simp at hi ⊢; omega)
  · refine ⟨(Fin.last t).natAdd t,?_⟩
    simp only [line,Fin.addCases_right,hh,Fin.val_last]
    exact fun x i hi => False.elim ((Nat.not_le.mpr i.isLt) hi)

theorem ResPC.of_cover {U : Finset (MvPolynomial σ F)} (hu : (↑U : Set _) ⊆ A)
    (hc : ∀ x, ∃ P ∈ U, booleanEval P x = 1) (he : ∀ P ∈ U, Encoded P a) :
    ∃ n, n+1 = 2*U.card ∧ Nonempty (ResPC A a n) := by
  obtain ⟨P₀,h₀,_⟩ := hc (fun _ => false)
  let T := U.erase P₀
  let e := (Fintype.equivFin T).symm
  have ht (i) : (e i).val ∈ U := (Finset.mem_erase.mp (e i).property).2
  refine ⟨_,?_,eliminate P₀ (hu h₀) (fun i => (e i).val) (fun i => hu (ht i)) ?_
    (fun i => he _ (ht i))⟩
  · rw [Fintype.card_coe]
    have := Finset.card_erase_add_one h₀
    unfold T
    omega
  · intro x
    obtain ⟨Q,hQ,h⟩ := hc x
    by_cases he : Q = P₀
    · exact .inl (he ▸ h)
    let y : T := ⟨Q,Finset.mem_erase.mpr ⟨he,hQ⟩⟩
    refine .inr ⟨e.symm y,?_⟩
    rw [e.apply_symm_apply]
    exact h

end Ramsey

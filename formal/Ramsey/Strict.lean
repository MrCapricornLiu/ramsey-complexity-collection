module
public import Ramsey.EquationCover
public import Ramsey.EquationShort

@[expose] public section

/-! # Exact node counts with original input lines

Inputs are indexed disjunctions of equations. An initial node must be the
given disjunction itself. The indicator polynomials used to count inputs
do not determine which disjunctions can be placed at initial nodes.
-/

noncomputable section
open scoped Classical
open MvPolynomial Module
namespace Ramsey

variable {σ I F : Type} [Field F] {a n t : ℕ}
  {C : I → Finset (MvPolynomial σ F)} {P : I → MvPolynomial σ F}

/-- The inference rule and contradiction condition are those of `ResPC`.
Only the initial rule changes. -/
structure StrictResPC (C : I → Finset (MvPolynomial σ F)) (a n : ℕ) where
  line : Fin n → Finset (MvPolynomial σ F)
  bound : ∀ i, ∀ q ∈ line i, q.totalDegree ≤ a
  rule : ∀ i, (∃ j, line i = C j) ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, falsifies (line i) x →
      falsifies (line j) x ∨ falsifies (line k) x
  root : ∃ i, ∀ x, falsifies (line i) x

namespace StrictResPC

def toResPC (π : StrictResPC C a n)
    (hp : ∀ i x, falsifies (C i) x ↔ booleanEval (P i) x = 1) :
    ResPC (Set.range P) a n where
  line := π.line
  bound := π.bound
  rule i := by
    rcases π.rule i with ⟨j,hj⟩ | h
    · rw [hj]
      exact .inl ⟨P j,⟨j,rfl⟩,fun x => (hp j x).mp⟩
    · exact .inr h
  root := π.root

/-- Choose one original index per indicator. No injectivity of `P` is needed. -/
theorem small_cover (π : StrictResPC C a n)
    (hp : ∀ i x, falsifies (C i) x ↔ booleanEval (P i) x = 1) :
    ∃ U : Finset I, (∀ x, ∃ i ∈ U, falsifies (C i) x) ∧ 2 * U.card ≤ n + 1 := by
  obtain ⟨T,hT,hc,ht⟩ := (π.toResPC hp).small_cover
  have h (q : T) : ∃ i, P i = q.val := hT q.property
  choose f hf using h
  refine ⟨T.attach.image f,?_,(Nat.mul_le_mul_left 2 ?_).trans ht⟩
  · intro x
    obtain ⟨q,hq,hx⟩ := hc x
    let z : T := ⟨q,hq⟩
    refine ⟨f z,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),(hp _ _).mpr ?_⟩
    rw [hf]
    exact hx
  · exact Finset.card_image_le.trans (le_of_eq Finset.card_attach)

/-- List the `t + 2` inputs first. The next node uses inputs zero and one
to derive the disjunction over the remaining `t` indices. Its successive
tails use one input and one derived node each. -/
private theorem eliminate (f : Fin (t+2) → I)
    (hc : ∀ x, ∃ i, falsifies (C (f i)) x)
    (hd : ∀ i, ∀ q ∈ C (f i), q.totalDegree ≤ a)
    (he : ∀ i : Fin t, ∃ Q : MvPolynomial σ F, Q.totalDegree ≤ a ∧
      ∀ x, booleanEval Q x = 0 ↔ falsifies (C (f i.succ.succ)) x) :
    Nonempty (StrictResPC C a ((t+2)+(t+1))) := by
  choose Q hQ heQ using he
  let H (r : Fin (t+1)) :=
    (Finset.univ.filter (fun i : Fin t => r.val ≤ i.val)).image Q
  have hh (r : Fin (t+1)) (x : σ → Bool) : falsifies (H r) x ↔
      ∀ i : Fin t, r.val ≤ i.val → ¬ falsifies (C (f i.succ.succ)) x := by
    simp only [falsifies,H,Finset.forall_mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,ne_eq,heQ]
  let line : Fin ((t+2)+(t+1)) → Finset (MvPolynomial σ F) := Fin.addCases (C ∘ f) H
  refine ⟨⟨line,?_,?_,?_⟩⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [line,Fin.addCases_left,Function.comp_apply] using hd i
    | right r =>
      rw [show line _ = H r from Fin.addCases_right r]
      intro q hq
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact hQ j
  · intro i
    induction i using Fin.addCases with
    | left i => exact .inl ⟨f i,Fin.addCases_left i⟩
    | right r =>
      rw [show line _ = H r from Fin.addCases_right r]
      induction r using Fin.cases with
      | zero =>
        refine .inr ⟨(0 : Fin (t+2)).castAdd (t+1),(0 : Fin (t+1)).succ.castAdd (t+1),
          ?_,?_,?_⟩
        · simp [Fin.lt_def]
        · simp [Fin.lt_def]
        · simp only [line,Fin.addCases_left,Function.comp_apply]
          intro x hx
          obtain ⟨i,hi⟩ := hc x
          induction i using Fin.cases with
          | zero => exact .inl hi
          | succ j =>
            induction j using Fin.cases with
            | zero => exact .inr hi
            | succ j => exact False.elim ((hh _ _).mp hx j (Nat.zero_le _) hi)
      | succ r =>
        refine .inr ⟨r.succ.succ.castAdd (t+1),r.castSucc.natAdd (t+2),?_,?_,?_⟩
        · simp [Fin.lt_def]
          omega
        · simp [Fin.lt_def]
        · simp only [line,Fin.addCases_left,Fin.addCases_right,Function.comp_apply,hh]
          intro x hx
          by_cases hr : falsifies (C (f r.succ.succ)) x
          · exact .inl hr
          refine .inr fun i hi => ?_
          by_cases hir : i = r
          · exact hir.symm ▸ hr
          exact hx i (by simp at hi ⊢; omega)
  · refine ⟨(Fin.last t).natAdd (t+2),?_⟩
    simp only [line,Fin.addCases_right,hh,Fin.val_last]
    exact fun x i hi => False.elim ((Nat.not_le.mpr i.isLt) hi)

/-- A singleton cover is already a contradiction. With at least two
inputs the construction starts with a binary inference. -/
theorem of_cover {U : Finset I} (hc : ∀ x, ∃ i ∈ U, falsifies (C i) x)
    (hd : ∀ i ∈ U, ∀ q ∈ C i, q.totalDegree ≤ a)
    (he : ∀ i ∈ U, ∃ Q : MvPolynomial σ F, Q.totalDegree ≤ a ∧
      ∀ x, booleanEval Q x = 0 ↔ falsifies (C i) x) :
    Nonempty (StrictResPC C a (2 * U.card - 1)) := by
  by_cases h : U.card = 1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.card_singleton,Finset.mem_singleton,exists_eq_left] at hc ⊢
    exact ⟨⟨fun _ => C j,fun _ => hd j (Finset.mem_singleton_self _),
      fun _ => .inl ⟨j,rfl⟩,0,hc⟩⟩
  obtain ⟨j,hj,_⟩ := hc (fun _ => false)
  have hpos := Finset.card_pos.mpr (show U.Nonempty from ⟨j,hj⟩)
  obtain ⟨t,ht⟩ : ∃ t, U.card = t+2 := ⟨U.card-2,by omega⟩
  let e : Fin (t+2) ≃ U := (Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])).symm
  rw [show 2 * U.card - 1 = (t+2)+(t+1) by omega]
  refine eliminate (fun i => (e i).val) ?_ (fun i => hd _ (e i).property)
    (fun i => he _ (e i.succ.succ).property)
  intro x
  obtain ⟨k,hk,hx⟩ := hc x
  refine ⟨e.symm ⟨k,hk⟩,?_⟩
  rw [e.apply_symm_apply]
  exact hx

/-- Characterization by covers of the indexed inputs. The degree bound
applies to the original equations and to the new complement equations.
The bookkeeping polynomials `P i` are unrestricted. -/
theorem exact_size
    (hp : ∀ i x, falsifies (C i) x ↔ booleanEval (P i) x = 1)
    (hd : ∀ i, ∀ q ∈ C i, q.totalDegree ≤ a)
    (he : ∀ i, ∃ Q : MvPolynomial σ F, Q.totalDegree ≤ a ∧
      ∀ x, booleanEval Q x = 0 ↔ booleanEval (P i) x = 1) :
    (∃ s ≤ n, Nonempty (StrictResPC C a s)) ↔
      ∃ U : Finset I, (∀ x, ∃ i ∈ U, falsifies (C i) x) ∧ 2 * U.card ≤ n + 1 := by
  constructor
  · rintro ⟨s,hs,⟨π⟩⟩
    obtain ⟨U,hc,ht⟩ := π.small_cover hp
    exact ⟨U,hc,ht.trans (Nat.succ_le_succ hs)⟩
  rintro ⟨U,hc,ht⟩
  refine ⟨2 * U.card - 1,by omega,of_cover hc (fun i _ => hd i) ?_⟩
  intro i _
  obtain ⟨Q,hQ,h⟩ := he i
  exact ⟨Q,hQ,fun x => (h x).trans (hp i x).symm⟩

/-- If `U` has minimum cardinality among unsatisfiable subfamilies,
the minimum proof size is exactly `2 * U.card - 1`. -/
theorem minimum_size
    (hp : ∀ i x, falsifies (C i) x ↔ booleanEval (P i) x = 1)
    (hd : ∀ i, ∀ q ∈ C i, q.totalDegree ≤ a)
    (he : ∀ i, ∃ Q : MvPolynomial σ F, Q.totalDegree ≤ a ∧
      ∀ x, booleanEval Q x = 0 ↔ booleanEval (P i) x = 1)
    {U : Finset I} (hc : ∀ x, ∃ i ∈ U, falsifies (C i) x)
    (hm : ∀ V : Finset I, (∀ x, ∃ i ∈ V, falsifies (C i) x) → U.card ≤ V.card) :
    IsLeast {s | Nonempty (StrictResPC C a s)} (2 * U.card - 1) := by
  constructor
  · apply of_cover hc (fun i _ => hd i)
    intro i _
    obtain ⟨Q,hQ,h⟩ := he i
    exact ⟨Q,hQ,fun x => (h x).trans (hp i x).symm⟩
  · rintro s ⟨π⟩
    obtain ⟨V,hv,ht⟩ := π.small_cover hp
    have := hm V hv
    omega

variable {p W : ℕ}

section
variable [Fact p.Prime] [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]

/-- Only the complement equation is taken from `BitClause.encode`.
Its auxiliary disjunction does not replace the given initial line. -/
theorem bit_exact_size (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hp : ∀ i x, falsifies (C i) x ↔ booleanEval (P i) x = 1)
    (hd : ∀ i, ∀ q ∈ C i, q.totalDegree ≤ a)
    (hb : ∀ i, BitClause (P i) W) :
    (∃ s ≤ n, Nonempty (StrictResPC C a s)) ↔
      ∃ U : Finset I, (∀ x, ∃ i ∈ U, falsifies (C i) x) ∧ 2 * U.card ≤ n + 1 := by
  apply exact_size hp hd
  intro i
  obtain ⟨_,Q,_,hQ,_,h⟩ := (hb i).encode ha hw
  exact ⟨Q,hQ,h⟩

end

section CNF
variable (F)

/-- A literal `(z,b)` is true when the bit at `z` is `b`. Thus the equation
for a positive literal is `1 - X z = 0` and for a negative one is `X z = 0`. -/
def literal (l : σ × Bool) : MvPolynomial σ F :=
  if l.2 then 1 - X l.1 else X l.1

/-- The actual input disjunction in the standard CNF convention. -/
def clause (B : Finset (σ × Bool)) : Finset (MvPolynomial σ F) :=
  B.image (literal F)

def indicator (B : Finset (σ × Bool)) : MvPolynomial σ F :=
  ∏ l ∈ B, literal F l

theorem literal_degree (l : σ × Bool) : (literal F l).totalDegree ≤ 1 := by
  unfold literal
  split
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp

theorem literal_eval (l : σ × Bool) (x : σ → Bool) :
    booleanEval (literal F l) x = if x l.1 = l.2 then 0 else 1 := by
  obtain ⟨z,b⟩ := l
  cases b <;> cases h : x z <;> simp [literal,booleanEval,h]

theorem falsifies_clause (B : Finset (σ × Bool)) (x : σ → Bool) :
    falsifies (clause F B) x ↔ ∀ l ∈ B, x l.1 ≠ l.2 := by
  rw [falsifies,clause,Finset.forall_mem_image]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  rw [literal_eval]
  by_cases h : x l.1 = l.2 <;> simp [h]

theorem clause_contradiction_iff (B : Finset (σ × Bool)) :
    (∀ x, falsifies (clause F B) x) ↔ B = ∅ := by
  simp only [falsifies_clause]
  constructor
  · intro h
    exact Finset.eq_empty_of_forall_notMem fun l hl => h (fun _ => l.2) l hl rfl
  · rintro rfl
    simp

theorem indicator_one (B : Finset (σ × Bool)) (x : σ → Bool) :
    booleanEval (indicator F B) x = 1 ↔ ∀ l ∈ B, x l.1 ≠ l.2 := by
  rw [indicator,booleanEval,map_prod]
  change (∏ l ∈ B, booleanEval (literal F l) x) = 1 ↔ _
  simp only [literal_eval]
  constructor
  · intro h l hl he
    rw [Finset.prod_eq_zero hl] at h
    · exact zero_ne_one h
    · exact ite_eq_left he
  · intro h
    exact Finset.prod_eq_one fun l hl => ite_eq_right (h l hl)

theorem indicator_bit_clause {B : Finset (σ × Bool)} (hB : B.card ≤ W) :
    BitClause (indicator F B) W := by
  have ev (l : σ × Bool) (x : σ → Bool) :
      booleanEval (1 - literal F l) x = 1 - booleanEval (literal F l) x := by
    simp [booleanEval]
  refine ⟨B.image (fun l => 1 - literal F l),Finset.card_image_le.trans hB,?_,?_,?_⟩
  · rw [Finset.forall_mem_image]
    exact fun l _ => (totalDegree_sub _ _).trans (max_le (by simp) (literal_degree F l))
  · rw [Finset.forall_mem_image]
    intro l _ x
    rw [ev,literal_eval]
    split <;> simp
  · intro x
    rw [indicator_one,Finset.forall_mem_image]
    refine forall_congr' fun l => forall_congr' fun _ => ?_
    rw [ev,literal_eval]
    by_cases h : x l.1 = l.2 <;> simp [h]

variable [Fact p.Prime] [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
  {B : I → Finset (σ × Bool)}

/-- The size criterion in terms of the signed literals of the given CNF. -/
theorem cnf_exact_size (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hB : ∀ i, (B i).card ≤ W) :
    (∃ s ≤ n, Nonempty (StrictResPC (clause F ∘ B) a s)) ↔
      ∃ U : Finset I, (∀ x : σ → Bool, ∃ i ∈ U, ∀ l ∈ B i, x l.1 ≠ l.2) ∧
        2 * U.card ≤ n + 1 := by
  have hd (i : I) : ∀ q ∈ clause F (B i), q.totalDegree ≤ a := by
    rw [clause,Finset.forall_mem_image]
    exact fun l _ => (literal_degree F l).trans ha
  have hp (i : I) (x : σ → Bool) :
      falsifies ((clause F ∘ B) i) x ↔ booleanEval (indicator F (B i)) x = 1 :=
    (falsifies_clause F _ _).trans (indicator_one F _ _).symm
  simpa only [Function.comp_apply,falsifies_clause] using
    (bit_exact_size (n:=n) (C:=clause F ∘ B) (P:=indicator F ∘ B) ha hw hp hd
      (fun i => indicator_bit_clause F (hB i)))

/-- Exact number of nodes for a minimum unsatisfiable subformula `U`.
Both the cover and its minimality are stated directly on signed literals. -/
theorem cnf_minimum_size (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hB : ∀ i, (B i).card ≤ W) {U : Finset I}
    (hc : ∀ x : σ → Bool, ∃ i ∈ U, ∀ l ∈ B i, x l.1 ≠ l.2)
    (hm : ∀ V : Finset I, (∀ x : σ → Bool, ∃ i ∈ V, ∀ l ∈ B i, x l.1 ≠ l.2) →
      U.card ≤ V.card) :
    IsLeast {s | Nonempty (StrictResPC (clause F ∘ B) a s)} (2 * U.card - 1) := by
  have lower {s} (h : Nonempty (StrictResPC (clause F ∘ B) a s)) :
      2 * U.card - 1 ≤ s := by
    obtain ⟨V,hv,ht⟩ := (cnf_exact_size F ha hw hB (n:=s)).mp ⟨s,le_rfl,h⟩
    have := hm V hv
    omega
  obtain ⟨s,hs,hπ⟩ := (cnf_exact_size F ha hw hB (n:=2 * U.card - 1)).mpr ⟨U,hc,by omega⟩
  exact ⟨(le_antisymm hs (lower hπ)) ▸ hπ,fun _ => lower⟩

/-- Every finite unsatisfiable CNF in the width regime has a least
unsatisfiable subformula size `u` and a least proof size `2 * u - 1`. -/
theorem cnf_optimum [Finite I] (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) F * (p-1) * a)
    (hB : ∀ i, (B i).card ≤ W)
    (hu : ¬ ∃ x : σ → Bool, ∀ i, ∃ l ∈ B i, x l.1 = l.2) :
    ∃ u : ℕ, IsLeast {v | ∃ U : Finset I, U.card = v ∧
      ¬ ∃ x : σ → Bool, ∀ i ∈ U, ∃ l ∈ B i, x l.1 = l.2} u ∧
      IsLeast {s | Nonempty (StrictResPC (clause F ∘ B) a s)} (2 * u - 1) := by
  let _ := Fintype.ofFinite I
  let S (U : Finset I) := ∀ x : σ → Bool, ∃ i ∈ U, ∀ l ∈ B i, x l.1 ≠ l.2
  have hs (V : Finset I) :
      (¬ ∃ x : σ → Bool, ∀ i ∈ V, ∃ l ∈ B i, x l.1 = l.2) ↔ S V := by
    push Not
    rfl
  have hall : S Finset.univ := (hs _).mp (by simpa using hu)
  obtain ⟨U,hU,hm⟩ := Finset.exists_min_image (Finset.univ.filter S) Finset.card
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hall⟩⟩
  have hc := (Finset.mem_filter.mp hU).2
  have hmin (V : Finset I) (hv : S V) : U.card ≤ V.card :=
    hm V (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
  refine ⟨U.card,⟨⟨U,rfl,(hs U).mpr hc⟩,?_⟩,cnf_minimum_size F ha hw hB hc hmin⟩
  rintro _ ⟨V,rfl,hv⟩
  exact hmin V ((hs V).mp hv)

end CNF

end StrictResPC
end Ramsey

module
public import Ramsey.Unary.Model

@[expose] public section
/-! # Finite polynomial calculus refutations of unary clique

A sequence records a designated rule at every node. For a multiplication,
only the predecessor is charged. The charged family is computed from the
original polynomials and the original graph, before restricting any list.
The optional order axioms forbid inversions and ties between positions.
-/

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Unary

variable {ι V F : Type} {n q : ℕ} {R : V → V → Prop} {ordered : Bool}
variable {A : ι → V → Prop} {e : (ι × V) →₀ ℕ}

private lemma mem_vset {v : V} : v ∈ vset e ↔ ∃ z ∈ e.support, z.2 = v := mem_image

private lemma allowed (h : valid R A e) {z : ι × V} (hz : z ∈ e.support) :
    A z.1 z.2 := by
  obtain ⟨x, hx, he⟩ := h
  rw [← he z hz]
  exact hx.1 _ (mem_image_of_mem _ hz)

private lemma clique_of_valid (h : valid R A e) :
    ∀ u ∈ vset e, ∀ v ∈ vset e, u ≠ v → R u v := by
  obtain ⟨x, hx, he⟩ := h
  intro u hu v hv
  obtain ⟨z, hz, rfl⟩ := mem_vset.mp hu
  obtain ⟨w, hw, rfl⟩ := mem_vset.mp hv
  rw [← he z hz, ← he w hw]
  exact fun hne => hx.2 _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hw)
    (fun h => hne (congrArg x h))

private lemma vset_card_le : (vset e).card ≤ e.support.card := card_image_le

section Simulation

variable [Fintype V] [Field F] {C : Finset (Finset V)} {p r : MvPolynomial (ι × V) F}

private lemma replay_input (hp : Initial R (fun _ _ => True) p) :
    Proves R A q C p := by
  cases hp with
  | boolean z => exact .input (.boolean z)
  | row i => exact .input (.row i)
  | forbidden h h' => exact .input (.forbidden h h')
  | single i h => exact .input (.single i h)
  | outside h => exact False.elim (h trivial)

/-- A legal monomial confined to one position names at most one vertex,
even if its formal total degree is large. -/
private lemma times_row (hq : 2 ≤ q) (i : ι) (z : ι × V)
    (hp : Proves R A q C p) (scope : ∀ w ∈ p.vars, w.1 = i) :
    Proves R A q C (X z * p) := by
  refine .times z hp fun e he hv hc => ?_
  obtain ⟨x, _, hx⟩ := hv
  have hs : vset e ⊆ {x i} := by
    intro v h
    obtain ⟨w, hw, rfl⟩ := mem_vset.mp h
    rw [mem_singleton, ← hx w hw, scope w (support_subset_vars_of_mem_support he hw)]
  have h := card_le_card hs
  rw [hc, card_singleton] at h
  omega

private lemma replay_order [LinearOrder V] (hq : 2 ≤ q) {i j : ι} {u v : V}
    (h : A i u → A j v → u < v) (hvu : v ≤ u) :
    Proves R A q C (X (i,u) * X (j,v) : MvPolynomial (ι × V) F) := by
  by_cases hu : A i u
  · have hv : ¬ A j v := fun hv => (h hu hv).not_ge hvu
    apply times_row hq j _ (.input (.outside hv))
    simp [vars_X]
  · rw [mul_comm]
    apply times_row hq i _ (.input (.outside hu))
    simp [vars_X]

private lemma replay_zero (i : ι) : Proves R A q C (0 : MvPolynomial (ι × V) F) := by
  have h : Proves R A q C ((∑ v : V, X (i,v)) - (1 : MvPolynomial (ι × V) F)) :=
    .input (.row i)
  simpa using Proves.linear 0 0 h h

private lemma replay_add (hp : Proves R A q C p) (hr : Proves R A q C r) :
    Proves R A q C (p + r) := by
  simpa using Proves.linear 1 1 hp hr

private lemma replay_sub (hp : Proves R A q C p) (hr : Proves R A q C r) :
    Proves R A q C (p - r) := by
  simpa [sub_eq_add_neg] using Proves.linear 1 (-1) hp hr

private def rowDiff (i : ι) (T : Finset V) : MvPolynomial (ι × V) F :=
  (∏ v ∈ T, (1 - X (i,v))) + (∑ v ∈ T, X (i,v)) - 1

omit [Fintype V] in
private lemma rowDiff_scope (i : ι) (T : Finset V) :
    ∀ z ∈ (rowDiff (F := F) i T).vars, z.1 = i := by
  intro z hz
  rcases mem_union.mp (vars_sub_subset _ hz) with h | h
  · rcases mem_union.mp (vars_add_subset _ _ h) with hp | hs
    · obtain ⟨v, _, hv⟩ := mem_biUnion.mp (vars_prod _ hp)
      have hm := vars_sub_subset _ hv
      simp only [vars_one, vars_X, empty_union, mem_singleton] at hm
      simp [hm]
    · obtain ⟨v, _, hv⟩ := mem_biUnion.mp (vars_sum_subset _ _ hs)
      simp only [vars_X, mem_singleton] at hv
      simp [hv]
  · simp at h

private lemma replay_sum_pairs (i : ι) (v : V) (T : Finset V) (hv : v ∉ T) :
    Proves R A q C (∑ w ∈ T, X (i,v) * X (i,w) : MvPolynomial (ι × V) F) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty]; exact replay_zero i
  | @insert w T hw ih =>
    rw [sum_insert hw]
    exact replay_add (.input (.single i (fun h => hv (mem_insert.mpr (Or.inl h)))))
      (ih fun h => hv (mem_insert_of_mem h))

/-- Expanding a positive row clause inside PC uses multiplication only on
polynomials over that one row. Thus the simulation never charges a q-set. -/
private lemma replay_rowDiff (hq : 2 ≤ q) (i : ι) (T : Finset V) :
    Proves R A q C (rowDiff (F := F) i T) := by
  induction T using Finset.induction_on with
  | empty => simpa [rowDiff] using (replay_zero (R := R) (A := A) (F := F) (q := q) (C := C) i)
  | @insert v T hv ih =>
    have hx := times_row hq i (i,v) ih (rowDiff_scope i T)
    have hp := replay_add (replay_sub ih hx) (replay_sum_pairs i v T hv)
    have eq : rowDiff (F := F) i (insert v T) =
        (rowDiff i T - X (i,v) * rowDiff i T) + ∑ w ∈ T, X (i,v) * X (i,w) := by
      rw [rowDiff, prod_insert hv, sum_insert hv, rowDiff, ← mul_sum]
      ring
    rwa [eq]

theorem Proves.row_clause (hq : 2 ≤ q) (i : ι) :
    Proves R A q C (∏ v : V, (1 - X (i,v)) : MvPolynomial (ι × V) F) := by
  have hd := replay_rowDiff (R := R) (A := A) (F := F) (C := C) hq i univ
  have hp := replay_sub hd (.input (.row i))
  rw [rowDiff] at hp
  convert hp using 1
  abel

end Simulation

variable [LinearOrder ι] [LinearOrder V]

/-- Only positive exponents are tested. Distinct positions must be in
strictly increasing vertex order when order axioms are enabled. -/
def respectsOrder (e : (ι × V) →₀ ℕ) : Prop :=
  ∀ z ∈ e.support, ∀ w ∈ e.support, z.1 < w.1 → z.2 < w.2

variable [Fintype V] [Field F]

/-- Rules in topological order. Both standard forms of the row constraint
are permitted. Each displayed polynomial equality is a formal identity. -/
inductive SequenceStep (R : V → V → Prop) (ordered : Bool)
    (line : Fin n → MvPolynomial (ι × V) F) (t : Fin n) : Type
  | input (hp : Initial R (fun _ _ => True) (line t))
  | order (ho : ordered = true) (i j : ι) (hij : i < j) (u v : V) (hvu : v ≤ u)
      (he : line t = X (i,u) * X (j,v))
  | clause (i : ι) (he : line t = ∏ v : V, (1 - X (i,v)))
  | linear (j k : Fin n) (hj : j < t) (hk : k < t) (a b : F)
      (he : line t = a • line j + b • line k)
  | times (j : Fin n) (hj : j < t) (z : ι × V) (he : line t = line j * X z)

/-- A finite DAG with unrestricted reuse, on the full vertex set. -/
structure Sequence (ι F : Type) {V : Type} [LinearOrder ι] [LinearOrder V]
    [Fintype V] [Field F] (R : V → V → Prop) (ordered : Bool) (n : ℕ) where
  line : Fin n → MvPolynomial (ι × V) F
  rule : ∀ t, SequenceStep R ordered line t
  root : ∃ t, line t = 1

def SequenceStep.sources {line : Fin n → MvPolynomial (ι × V) F} {t : Fin n} :
    SequenceStep R ordered line t → Finset (Fin n)
  | .times j _ _ _ => {j}
  | _ => ∅

namespace Sequence

variable (π : Sequence ι F R ordered n)

/-- All distinct predecessor indices designated by multiplication rules. -/
def operands : Finset (Fin n) := univ.biUnion fun t => (π.rule t).sources

/-- Distinct exponent vectors on multiplication operands, before filtering. -/
def used : Finset ((ι × V) →₀ ℕ) := π.operands.biUnion fun j => (π.line j).support

/-- All distinct formal monomials in the refutation. -/
def monomials : Finset ((ι × V) →₀ ℕ) := univ.biUnion fun t => (π.line t).support

/-- Number of monomial occurrences after collecting each line separately. -/
def size : ℕ := ∑ t, (π.line t).support.card

/-- Maximum syntactic total degree over all lines. -/
def degree : ℕ := univ.sup fun t => (π.line t).totalDegree

/-- Vertex sets of exactly q vertices from legal monomials in the designated
operands. Repeated powers, positions and repeated occurrences are forgotten. -/
def charged (q : ℕ) : Finset (Finset V) :=
  (π.used.filter fun e => valid R (fun _ _ => True) e ∧
    (ordered = true → respectsOrder e) ∧ (vset e).card = q).image vset

theorem mem_operands (j : Fin n) :
    j ∈ π.operands ↔ ∃ (t : Fin n) (hj : j < t) (z : ι × V)
      (he : π.line t = π.line j * X z), π.rule t = .times j hj z he := by
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp h
    cases hs : π.rule t with
    | times k hk z he =>
      have hj : j = k := by simpa [hs, SequenceStep.sources] using ht
      subst k
      exact ⟨t, hk, z, he, hs⟩
    | _ => simp [hs, SequenceStep.sources] at ht
  · rintro ⟨t, hj, z, he, hs⟩
    exact mem_biUnion.mpr ⟨t, mem_univ _, by rw [hs]; exact mem_singleton_self _⟩

theorem mem_charged (W : Finset V) :
    W ∈ π.charged q ↔ ∃ j ∈ π.operands, ∃ e ∈ (π.line j).support,
      valid R (fun _ _ => True) e ∧ (ordered = true → respectsOrder e) ∧
      (vset e).card = q ∧ vset e = W := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨hu, hv, ho, hc⟩ := mem_filter.mp he
    obtain ⟨j, hj, hm⟩ := mem_biUnion.mp hu
    exact ⟨j, hj, e, hm, hv, ho, hc, rfl⟩
  · rintro ⟨j, hj, e, hm, hv, ho, hc, rfl⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,hm⟩, hv, ho, hc⟩)

theorem charged_clique {W : Finset V} (h : W ∈ π.charged q) :
    W.card = q ∧ ∀ u ∈ W, ∀ v ∈ W, u ≠ v → R u v := by
  obtain ⟨_, _, _, _, hv, _, hc, rfl⟩ := (π.mem_charged _).mp h
  exact ⟨hc, clique_of_valid hv⟩

theorem used_subset : π.used ⊆ π.monomials := by
  intro e he
  obtain ⟨j, _, hm⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨j, mem_univ j, hm⟩

theorem card_charged_le_used (q : ℕ) : (π.charged q).card ≤ π.used.card :=
  card_image_le.trans (card_filter_le _ _)

theorem card_charged_le_operands (q : ℕ) :
    (π.charged q).card ≤ ∑ j ∈ π.operands, (π.line j).support.card :=
  (π.card_charged_le_used q).trans card_biUnion_le

theorem card_charged_le_monomials (q : ℕ) : (π.charged q).card ≤ π.monomials.card :=
  (π.card_charged_le_used q).trans (card_le_card π.used_subset)

theorem card_monomials_le_size : π.monomials.card ≤ π.size := card_biUnion_le

theorem card_charged_le_size (q : ℕ) : (π.charged q).card ≤ π.size :=
  (π.card_charged_le_monomials q).trans π.card_monomials_le_size

/-- A charged set has a witness on an actual operand of degree at least q. -/
theorem operand_of_charged {W : Finset V} (h : W ∈ π.charged q) :
    ∃ j ∈ π.operands, π.line j ≠ 0 ∧ q ≤ (π.line j).totalDegree := by
  obtain ⟨j, hj, e, he, _, _, hc, _⟩ := (π.mem_charged _).mp h
  refine ⟨j, hj, fun hz => ?_, ?_⟩
  · simp [hz] at he
  calc
    q = (vset e).card := hc.symm
    _ ≤ e.support.card := vset_card_le
    _ = ∑ _z ∈ e.support, (1:ℕ) := by simp
    _ ≤ e.sum (fun _ n => n) := sum_le_sum fun z hz =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
    _ ≤ _ := le_totalDegree he

/-- Multiplication by a variable increases the formal degree by exactly one. -/
theorem degree_of_charged (h : (π.charged q).Nonempty) : q+1 ≤ π.degree := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨j, hj, hn, hd⟩ := π.operand_of_charged hW
  obtain ⟨t, _, z, he, _⟩ := (π.mem_operands j).mp hj
  calc
    q+1 ≤ (π.line j).totalDegree + 1 := Nat.succ_le_succ hd
    _ = (π.line t).totalDegree := by
      rw [he, totalDegree_mul_of_isDomain hn (X_ne_zero _), totalDegree_X]
    _ ≤ π.degree := le_sup (f := fun i => (π.line i).totalDegree) (mem_univ t)

/-- Replaying under narrower lists changes which operand monomials can
remain legal. Every one still eligible for payment was already charged
in the original refutation, including its required ordering. -/
theorem proves_line (A : ι → V → Prop) (hq : 2 ≤ q)
    (sep : ordered = true → ∀ i j, i < j → ∀ u v, A i u → A j v → u < v)
    (t : Fin n) : Proves R A q (π.charged q) (π.line t) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    cases hs : π.rule t with
    | input hp => exact replay_input hp
    | order ho i j hij u v hvu he =>
      rw [he]
      exact replay_order hq (sep ho i j hij u v) hvu
    | clause i he =>
      rw [he]
      exact .row_clause hq i
    | linear j k hj hk a b he =>
      rw [he]
      exact .linear a b (ih j hj) (ih k hk)
    | times j hj z he =>
      have hm := (π.mem_operands j).mpr ⟨t, hj, z, he, hs⟩
      rw [he, mul_comm]
      refine .times z (ih j hj) fun e he hv hc => (π.mem_charged _).mpr
        ⟨j, hm, e, he, ?_, ?_, hc, rfl⟩
      · obtain ⟨x, hx, ha⟩ := hv
        exact ⟨x, ⟨fun _ _ => trivial, hx.2⟩, ha⟩
      · exact fun ho w hw y hy hwy =>
          sep ho _ _ hwy _ _ (allowed hv hw) (allowed hv hy)

/-- The original charged family suffices simultaneously for every choice
of lists that separates positions whenever order axioms are enabled. -/
theorem proves (A : ι → V → Prop) (hq : 2 ≤ q)
    (sep : ordered = true → ∀ i j, i < j → ∀ u v, A i u → A j v → u < v) :
    Proves R A q (π.charged q) (1 : MvPolynomial (ι × V) F) := by
  obtain ⟨t, ht⟩ := π.root
  exact ht ▸ π.proves_line A hq sep t

end Sequence
end Ramsey.Unary

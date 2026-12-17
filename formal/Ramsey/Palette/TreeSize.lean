module
public import Ramsey.Palette.Compile

@[expose] public section

/-! # From the size of a resolution tree to polynomial calculus degree

Temporarily set every literal of the current clause to zero. An input
clause then gives a contradiction in its original degree. At a resolution
step, first refute the smaller premise under its extra unit assumption.
Discharging that assumption costs one degree and derives the unit needed
by the other premise. This second proof incurs no degree surcharge.
-/

noncomputable section
open Finset MvPolynomial Ramsey
namespace BinaryRamsey.Branch

variable {σ ι F : Type} [Field F] {A : Set (MvPolynomial σ F)} {D : ℕ}

/-- The truth indicator of the literal `z = b`. -/
private def bitLit (z : σ) (b : Bool) : MvPolynomial σ F :=
  if b then X z else 1 - X z

private theorem bitLit_degree (z : σ) (b : Bool) : (bitLit (F := F) z b).totalDegree ≤ 1 := by
  cases b
  · exact (totalDegree_sub _ _).trans (by simp)
  · exact (totalDegree_X _).le

private theorem bitLit_add (z : σ) (b : Bool) :
    bitLit (F := F) z (!b) + bitLit z b = 1 := by
  cases b <;> simp [bitLit]

/-- Substitute a derivation for an additional input, in the same degree. -/
private theorem replace_input {u p : MvPolynomial σ F}
    (h : PC (insert u A) D p) (hu : PC A D u) : PC A D p := by
  induction h with
  | input hp hd =>
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact hu
    · exact .input hp hd
  | boolean z hd => exact .boolean z hd
  | linear c d _ _ ihp ihq => exact .linear c d ihp ihq
  | times z _ hd ih => exact .times z ih hd

private theorem times_bitLit {p : MvPolynomial σ F} (h : PC A D p) (hd : p.totalDegree < D)
    (z : σ) (b : Bool) : PC A D (bitLit z b * p) := by
  have hm := PC.times z h (by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    exact hd)
  cases b
  · simpa [bitLit, sub_eq_add_neg, add_mul] using PC.linear 1 (-1) h hm
  · exact hm

/-- Multiply all lines by the opposite literal. In the multiplication
case, commute the multipliers and use the original product's degree bound. -/
private theorem discharge_bitLit {z : σ} {b : Bool} {p : MvPolynomial σ F}
    (h : PC (insert (bitLit z b) A) D p) (hD : 1 ≤ D) :
    PC A (D+1) (bitLit z (!b) * p) := by
  induction h with
  | input hp hd =>
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · have hb : PC A (D+1) (X z ^ 2 - X z) := .boolean z (by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [totalDegree_X_pow]
          omega
        · rw [totalDegree_X]
          omega)
      have he : bitLit (F := F) z (!b) * bitLit z b = -(X z ^ 2 - X z) := by
        cases b <;> simp [bitLit] <;> ring
      rw [he]
      simpa using PC.linear (-1) 0 hb hb
    · exact times_bitLit (.input hp (Nat.le_succ_of_le hd)) (Nat.lt_succ_of_le hd) _ _
  | boolean w hd =>
    exact times_bitLit (.boolean w (Nat.le_succ_of_le hd)) (Nat.lt_succ_of_le hd) _ _
  | linear c d _ _ ihp ihq =>
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    exact .linear c d ihp ihq
  | @times q w _ hd ih =>
    have hm : (bitLit (F := F) z (!b) * (X w * q)).totalDegree ≤ D+1 := by
      refine (totalDegree_mul _ _).trans ?_
      rw [add_comm]
      exact add_le_add hd (bitLit_degree _ _)
    rw [mul_left_comm] at hm ⊢
    exact .times w ih hm

private theorem combine_units {z : σ} {b : Bool} (hD : 1 ≤ D)
    (small : PC (insert (bitLit z b) A) D 1)
    (large : PC (insert (bitLit z (!b)) A) (D+1) 1) : PC A (D+1) 1 :=
  replace_input large (by simpa only [mul_one] using discharge_bitLit small hD)

private theorem prod_bitLit_degree (z : ι → σ) (b : ι → Bool) (T : Finset ι) :
    (∏ i ∈ T, bitLit (F := F) (z i) (b i)).totalDegree ≤ T.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ T, 1 := sum_le_sum fun i _ => bitLit_degree _ _
    _ = _ := by simp

/-- If all the opposite literals are zero, the product is one. Expand
`1 - L * P = (1 - L) + L * (1 - P)` using only legal PC steps. -/
private theorem units_product (z : ι → σ) (b : ι → Bool) (T : Finset ι)
    (hd : T.card ≤ D) (hu : ∀ i ∈ T, bitLit (z i) (!(b i)) ∈ A) (h₀ : PC A D 0) :
    PC A D (1 - ∏ i ∈ T, bitLit (z i) (b i)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h₀
  | insert i T hi ih =>
    rw [card_insert_of_notMem hi] at hd
    rw [forall_mem_insert] at hu
    rw [prod_insert hi]
    have hp := ih (Nat.le_of_succ_le hd) hu.2
    have hmul := times_bitLit hp (by
      refine (totalDegree_sub _ _).trans_lt (max_lt ?_ ?_)
      · rw [totalDegree_one]
        omega
      · exact (prod_bitLit_degree _ _ _).trans_lt hd) (z i) (b i)
    have hl := PC.input hu.1 ((bitLit_degree _ _).trans (by omega : 1 ≤ D))
    simpa only [one_smul, mul_sub, mul_one, ← add_sub_assoc, bitLit_add] using
      PC.linear 1 1 hl hmul

variable {m n k t : ℕ} {g : RG m} {S : Finset (Variable m)} {C : Clause m}
    {B : Set (MvPolynomial (Variable m) F)}

/-- A falsified input yields a contradiction within the input width.
Index the two blocks by a disjoint sum so each factor is charged once. -/
private theorem input_with_units (h : IsInput (simple g) C)
    (hB : cliqueInputs (Positions m) F g ⊆ B)
    (hu : ∀ z b, ({z},b) ∈ C → bitLit z b ∈ B)
    (hd : 2*m ≤ D) : PC B D 1 := by
  obtain ⟨i,j,hij,x,y,hbad,rfl⟩ := h
  let z : Fin m ⊕ Fin m → Variable m := Sum.elim (fun r => (i,r)) (fun r => (j,r))
  let b : Fin m ⊕ Fin m → Bool := Sum.elim x y
  have hcard : (univ : Finset (Fin m ⊕ Fin m)).card ≤ D := by
    simpa [two_mul] using hd
  have hin : (∏ r, bitLit (z r) (b r)) ∈ B := by
    apply hB
    rw [Fintype.prod_sum_type]
    exact (cliqueInputs_iff g _).mpr ⟨i,j,hij,x,y,hbad,rfl⟩
  have hp := PC.input hin ((prod_bitLit_degree z b _).trans hcard)
  have hall : ∀ r, bitLit (z r) (!(b r)) ∈ B := by
    rintro (r | r)
    · exact hu _ _ (mem_union_left _ (mem_image.mpr ⟨r,mem_univ _,rfl⟩))
    · exact hu _ _ (mem_union_right _ (mem_image.mpr ⟨r,mem_univ _,rfl⟩))
  have hc := units_product z b univ hcard (fun r _ => hall r)
    (by simpa using PC.linear 0 0 hp hp)
  simpa using PC.linear 1 1 hc hp

private theorem insert_units {C' : Clause m} (hu : ∀ z b, ({z},b) ∈ C → bitLit z b ∈ B)
    (hs : C' ⊆ C) (z : Variable m) (v : Bool) :
    ∀ w b, ({w},b) ∈ insert ({z},v) C' → bitLit w b ∈ insert (bitLit z v) B := by
  intro w b h
  rcases mem_insert.mp h with he | hmem
  · have hw : w = z := singleton_injective (congrArg Prod.fst he)
    have hb : b = v := congrArg Prod.snd he
    rw [hw,hb]
    exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (hu _ _ (hs hmem))

private theorem tree_pos (h : LiteralTree (simple g) S C n k) : 0 < k := by
  cases h <;> omega

/-- The context consists of inputs, so the smaller premise can be treated
at a lower degree. The larger premise can assume its new unit as an input
because a proof of that unit is available at the larger degree. -/
private theorem pc_under_units (h : LiteralTree (simple g) S C n k) (hk : k+1 < 2^(t+2))
    (hB : cliqueInputs (Positions m) F g ⊆ B) (hu : ∀ z b, ({z},b) ∈ C → bitLit z b ∈ B) :
    PC B (2*m+t) 1 := by
  induction h generalizing t B with
  | input h => exact input_with_units h hB hu (by omega)
  | @resolve S L R n l r z _ _ left right ihl ihr =>
    cases t with
    | zero =>
      have hl := tree_pos left
      have hr := tree_pos right
      norm_num at hk
      omega
    | succ t =>
      have hD : 1 ≤ 2*m+t := by
        have := z.2.isLt
        omega
      have first (u : ℕ) (hl : l+1 < 2^(u+2)) :
          PC (insert (bitLit z false) B) (2*m+u) 1 :=
        ihl hl (hB.trans (Set.subset_insert _ _))
          (insert_units hu subset_union_left z false)
      have second (u : ℕ) (hr : r+1 < 2^(u+2)) :
          PC (insert (bitLit z true) B) (2*m+u) 1 :=
        ihr hr (hB.trans (Set.subset_insert _ _))
          (insert_units hu subset_union_right z true)
      have half : l+r+1+1 < 2^(t+2) * 2 := by
        rw [← pow_succ]
        exact hk
      rcases le_total l r with hl | hr
      · exact combine_units (b := false) hD (first t (by omega)) (second (t+1) (by omega))
      · exact combine_units (b := true) hD (second t (by omega)) (first (t+1) (by omega))

/-- A tree with `k` nodes has `(k+1)/2` leaves. If this is strictly less
than `2^(t+1)`, the degree cost above input width is at most `t`. -/
theorem LiteralTree.pc_size_lt (h : LiteralTree (simple g) ∅ ∅ n k)
    (hk : k+1 < 2^(t+2)) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (2*m+t) 1 :=
  pc_under_units h hk (Set.Subset.refl _) (by simp)

/-- An upper bound on the number of leaves may be used directly. -/
theorem LiteralTree.pc_log_bound {N : ℕ} (h : LiteralTree (simple g) ∅ ∅ n k)
    (hk : (k+1)/2 ≤ N) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (2*m + Nat.log 2 N) 1 := by
  refine h.pc_size_lt ?_ F
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [pow_succ]
  omega

/-- The degree cost above input width is at most the floor of the
base-two logarithm of the number of leaves. -/
theorem LiteralTree.pc_log (h : LiteralTree (simple g) ∅ ∅ n k) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (2*m + Nat.log 2 ((k+1)/2)) 1 :=
  h.pc_log_bound le_rfl F

/-- A resolution tree of size at most `2^t` gives a PC refutation in
degree at most `2*m+t` over every field, regardless of tree height. -/
theorem LiteralTree.pc_size (h : LiteralTree (simple g) ∅ ∅ n k)
    (hk : k ≤ 2^t) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (2*m+t) 1 := by
  refine h.pc_size_lt ?_ F
  rw [pow_add]
  have := Nat.two_pow_pos t
  norm_num
  omega

end BinaryRamsey.Branch

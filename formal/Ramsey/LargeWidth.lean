module
public import Ramsey.Products
public import Ramsey.Leaf
public import Ramsey.Bridge

@[expose] public section

/-! # An upper bound at the input width

This uses the arity-two semantic rule. Each running disjunction is
represented by a constant and the product of all its satisfaction bits.
-/

noncomputable section
open scoped Classical BigOperators
namespace Ramsey.Parity

variable {σ ι : Type} {w n : ℕ} {L : Set (Point σ) → Prop}

theorem prefix_proof (P : Fin n → Func σ) (hp : ∀ i, P i ∈ V σ w)
    (hl : ∀ i, L {x | P i x ≠ 0}) (hc : ∀ x, ∃ i, P i x ≠ 0) :
    Nonempty (DepthFour L w (n+n+1) (n+n)) := by
  let Q := fun i : Fin n => ∏ j ∈ Finset.Iic i, (1 - P j)
  let H := fun i : Fin n => (1 : Func σ) - Q i
  have hq (i : Fin n) (x : Point σ) :
      H i x ≠ 0 ↔ ∃ j ≤ i, P j x ≠ 0 := by
    have h : Q i x = 1 ↔ ∀ j ≤ i, P j x = 0 := by
      unfold Q
      rw [Finset.prod_apply]
      constructor
      · intro he j hj
        by_contra hz
        have hon : P j x = 1 := (show ∀ y : K, y ≠ 0 → y = 1 by decide) _ hz
        have hn := Finset.prod_eq_zero
          (f := fun k => ((1 : Func σ) - P k) x) (Finset.mem_Iic.mpr hj) (by simp [hon])
        exact zero_ne_one (hn.symm.trans he)
      · intro h
        apply Finset.prod_eq_one
        intro j hj
        simp [h j (Finset.mem_Iic.mp hj)]
    have he : H i x = 0 ↔ Q i x = 1 := by
      change 1 - Q i x = 0 ↔ _
      rw [sub_eq_zero, eq_comm]
    rw [ne_eq,he,h]
    push Not
    rfl
  let D : Option (Fin n ⊕ Fin n) → Func σ := fun o => o.elim 1 (Sum.elim P Q)
  have ht : ∀ u, ∃ A ≤ V σ w, zeroTest A = D u := by
    rintro (_|i|i)
    · exact ⟨⊥,bot_le,by ext; simp [D,zeroTest]⟩
    · simpa [D] using product_test {i} P (w:=w) (fun j _ => hp j)
    · exact product_test (Finset.Iic i) (fun j => 1 - P j)
        (fun j _ => Submodule.sub_mem _ (one_V _ _) (hp j))
  choose A ha hz using ht
  let e : Option (Fin n ⊕ Fin n) ≃ Fin (n+n+1) := Fintype.equivFinOfCardEq (by simp)
  let atom := fun j => A (e.symm j)
  let B := Submodule.span K (Set.range fun j => zeroTest (atom j))
  have mem (u) : D u ∈ B :=
    Submodule.subset_span ⟨e u,by simpa only [atom,e.symm_apply_apply] using hz u⟩
  let line : Fin (n+n) → Func σ := Fin.addCases P H
  refine ⟨⟨atom,fun i => ha _,line,?_,?_,?_⟩⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [show line _ = P i from Fin.addCases_left i]
      exact mem (some (.inl i))
    | right i =>
      rw [show line _ = H i from Fin.addCases_right i]
      exact Submodule.sub_mem B (mem none) (mem (some (.inr i)))
  · intro i
    induction i using Fin.addCases with
    | left i => exact .inl (by simpa [line] using hl i)
    | right i =>
      right
      have hlt : i.castAdd n < i.natAdd n := by
        change i.val < n + i.val
        omega
      by_cases hi : i.val = 0
      · refine ⟨i.castAdd n,i.castAdd n,hlt,hlt,?_⟩
        simp only [line, Fin.addCases_left, Fin.addCases_right, hq]
        rintro x ⟨j,hj,hx⟩
        have he : j = i := by omega
        exact .inl (he ▸ hx)
      · let u : Fin n := ⟨i.val-1,by omega⟩
        have hu : u.natAdd n < i.natAdd n := by simp [Fin.lt_def,u]; omega
        refine ⟨i.castAdd n,u.natAdd n,hlt,hu,?_⟩
        simp only [line, Fin.addCases_left, Fin.addCases_right, hq]
        rintro x ⟨j,hj,hx⟩
        rcases hj.eq_or_lt with h | h
        · exact .inl (h ▸ hx)
        · exact .inr ⟨j,by change j.val ≤ i.val - 1; omega,hx⟩
  · obtain ⟨j,_⟩ := hc (fun _ => false)
    have hn := j.isLt
    let last : Fin n := ⟨n-1,by omega⟩
    refine ⟨last.natAdd n,?_⟩
    funext x
    have h : H last x ≠ 0 := by
      obtain ⟨i,hi⟩ := hc x
      exact (hq last x).mpr ⟨i,by change i.val ≤ n - 1; omega,hi⟩
    simpa only [line,Fin.addCases_right,Pi.one_apply] using (show ∀ y : K, y ≠ 0 → y = 1 by decide) _ h

end Ramsey.Parity

open Ramsey Ramsey.Parity
namespace BinaryRamsey

/-- One index per original clause: the pair of positions is increasing
and assignments to that pair are ordered. -/
abbrev ClauseIndex (m : ℕ) :=
  {z : Position m × Position m // z.1 < z.2} × Vertex m × Vertex m

theorem clause_index_bound (m : ℕ) :
    Fintype.card (ClauseIndex m) ≤ (3*m)^2 * (2^m)^2 := by
  unfold ClauseIndex
  rw [Fintype.card_prod,Fintype.card_prod]
  refine Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ?_) ?_
  · simp [Position,sq]
  · simp [Vertex,sq]

/-- At the input width, an unsatisfiable Ramsey formula with c clauses
has a two-premise proof with 2c lines and at most 2c+1 distinct terms. -/
theorem Unsat.large_width {m w : ℕ} (g : RG m) (hu : Unsat (simple g))
    (hw : 2*m+1 ≤ w) :
    let c := Fintype.card (ClauseIndex m)
    ∃ D : ProductProof (leaf (Positions m) g) w (c+c), D.used.card ≤ c+c+1 := by
  intro c
  let e : Fin c ≃ ClauseIndex m := (Fintype.equivFin _).symm
  let p (z : ClauseIndex m) := booleanEval
    (ramseyInput (F:=K) g z.1.val.1 z.1.val.2 z.2.1 z.2.2)
  have hp (i : Fin c) : p (e i) ∈ V (Variable m) w := by
    refine V_mono _ hw ?_
    simpa only [Fintype.card_fin] using input_degree g (e i).1.val.1 (e i).1.val.2
      (e i).2.1 (e i).2.2
  have hl (i : Fin c) : leaf (Positions m) g {x | p (e i) x ≠ 0} :=
    ⟨_,_,(e i).1.property.ne,(e i).2.1,(e i).2.2,fun x hx =>
      (show ∀ y : K, y ≠ 0 → y = 1 by decide) _ hx⟩
  have hc (a : Assignment m) : ∃ i, p (e i) a ≠ 0 := by
    have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat a C := by
      by_contra! hs
      exact hu ⟨a,hs⟩
    obtain ⟨_,⟨i,j,hij,x,y,rfl⟩,hc⟩ := hv
    refine ⟨e.symm (⟨(i,j),hij⟩,x,y),?_⟩
    rw [e.apply_symm_apply]
    change booleanEval (ramseyInput (F:=K) g i j x y) a ≠ 0
    rw [booleanEval_ramseyInput,ite_eq_left ((sat_clause g a i j x y).mp hc)]
    exact one_ne_zero
  obtain ⟨π⟩ := prefix_proof (fun i => p (e i)) hp hl hc
  obtain ⟨D,_,hd⟩ := π.products
  exact ⟨D,hd⟩

end BinaryRamsey

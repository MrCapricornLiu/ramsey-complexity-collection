module
public import Ramsey.Core.Exact

@[expose] public section

/-! # A proof from a partition by products

Use one line per cell and one line per nontrivial prefix. At a point of
the cube only one cell contributes, so prefix sums have the desired
supports and all lines use the very same products.
-/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Parity

variable {σ : Type} {n w : ℕ} {L : Set (Point σ) → Prop}

/-- A partition into n initial supports, each given by one product, yields
a dictionary of size n with exactly 2n−1 lines, including the inputs. -/
theorem partition_products (D : Fin n → Func σ) (hp : ∀ i, IsProduct w (D i))
    (hl : ∀ i, L {x | D i x ≠ 0}) (hc : ∀ x, ∃! i, D i x ≠ 0) :
    Nonempty (DepthFour L w n (2*n-1)) := by
  have ht (i) : ∃ A ≤ V σ w, zeroTest A = D i := by
    obtain ⟨ι,S,p,hp',he⟩ := hp i
    rw [he]
    exact product_test S p hp'
  choose A ha hz using ht
  let M := Submodule.span K (Set.range fun i => zeroTest (A i))
  have hm (i) : D i ∈ M := Submodule.subset_span ⟨i,hz i⟩
  let H (i : Fin n) := ∑ j ∈ Iic i, D j
  have hH (i : Fin n) (x : Point σ) :
      H i x ≠ 0 ↔ ∃ j ≤ i, D j x ≠ 0 := by
    rw [show H i x = ∑ j ∈ Iic i, D j x from sum_apply _ _ _]
    constructor
    · intro h
      obtain ⟨j,hj,hx⟩ := exists_ne_zero_of_sum_ne_zero h
      exact ⟨j,mem_Iic.mp hj,hx⟩
    rintro ⟨j,hj,hx⟩
    rw [sum_eq_single_of_mem j (mem_Iic.mpr hj)]
    · exact hx
    intro k _ hkj
    exact not_ne_iff.mp fun hk => hkj ((hc x).unique hk hx)
  obtain ⟨t,_⟩ := (hc (fun _ => false)).exists
  have hn : 1 ≤ n := (Nat.zero_le t.val).trans_lt t.isLt
  rw [two_mul, Nat.add_sub_assoc hn]
  let next : Fin (n-1) → Fin n := fun j => ⟨j.val+1,by omega⟩
  let line : Fin (n+(n-1)) → Func σ := Fin.addCases D (fun j => H (next j))
  -- The first prefix is already the first input line.
  let pref (i : Fin n) : Fin (n+(n-1)) :=
    if h : i.val = 0 then i.castAdd (n-1) else Fin.natAdd n (⟨i.val-1,by omega⟩ : Fin (n-1))
  have eq (i : Fin n) : line (pref i) = H i := by
    unfold pref
    split
    next hi =>
      rw [show line _ = D i from Fin.addCases_left i]
      have he : Iic i = {i} := by ext j; simp only [mem_Iic,mem_singleton]; omega
      simp [H,he]
    next hi =>
      simp only [line,Fin.addCases_right]
      exact congrArg H (Fin.ext (by simp only [next]; omega))
  refine ⟨⟨A,ha,line,?_,?_,?_⟩⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa [line] using hm i
    | right i =>
      simp only [line,Fin.addCases_right,H]
      exact Submodule.sum_mem _ fun j _ => hm j
  · intro i
    induction i using Fin.addCases with
    | left i => exact .inl (by simpa [line] using hl i)
    | right i =>
      let u : Fin n := ⟨i.val, by omega⟩
      have h₁ : (next i).castAdd (n-1) < i.natAdd n := by
        simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd,next]
        omega
      have h₂ : pref u < i.natAdd n := by
        unfold pref
        split
        · change i.val < n + i.val
          omega
        next hi =>
          change i.val ≠ 0 at hi
          change n + (i.val-1) < n + i.val
          omega
      refine .inr ⟨(next i).castAdd (n-1),pref u,h₁,h₂,?_⟩
      rw [eq]
      simp only [line,Fin.addCases_left,Fin.addCases_right,hH]
      rintro x ⟨j,hj,hx⟩
      rcases hj.eq_or_lt with he|hlt
      · exact .inl (he ▸ hx)
      · exact .inr ⟨j,by change j.val ≤ i.val; exact Nat.le_of_lt_succ hlt,hx⟩
  · let last : Fin n := ⟨n-1, by omega⟩
    refine ⟨pref last,?_⟩
    rw [eq]
    funext x
    obtain ⟨j,hj⟩ := (hc x).exists
    have hx : H last x ≠ 0 := (hH last x).mpr ⟨j,by change j.val ≤ n-1; omega,hj⟩
    exact (show ∀ b : K, b ≠ 0 → b = 1 by decide) _ hx

end Ramsey.Parity

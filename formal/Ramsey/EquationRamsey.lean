module
public import Ramsey.EquationShort
public import Ramsey.LargeWidth

@[expose] public section

/-! # Application of the short semantic proof to the binary Ramsey inputs -/

noncomputable section
open scoped Classical
open MvPolynomial Module Ramsey
namespace BinaryRamsey

set_option synthInstance.maxSize 1024
variable {m : ℕ} {F : Type} [Field F]

private def mis (z : Variable m) (b : Bool) : MvPolynomial (Variable m) F :=
  if b then 1 - X z else X z

private theorem mis_deg (z : Variable m) (b : Bool) :
    (mis (F:=F) z b).totalDegree ≤ 1 := by
  cases b
  · simp [mis]
  · exact (totalDegree_sub _ _).trans (by simp)

private theorem mis_bool (z : Variable m) (b : Bool) (u : Assignment m) :
    booleanEval (mis (F:=F) z b) u = if u z = b then 0 else 1 := by
  cases h : u z <;> cases b <;> simp [booleanEval,mis,h]

theorem ramsey_bit_clause (g : RG m) (i j : Position m) (x y : Vertex m) :
    BitClause (ramseyInput (F:=F) g i j x y) (2*m+1) := by
  let L : Option (Fin m ⊕ Fin m) → MvPolynomial (Variable m) F
    | none => if x = y then 0 else mis none (!(edge g x y))
    | some (.inl b) => mis (some (i,b)) (x b)
    | some (.inr b) => mis (some (j,b)) (y b)
  refine ⟨Finset.univ.image L,Finset.card_image_le.trans (by simp [two_mul]),?_,?_,?_⟩
  · rw [Finset.forall_mem_image]
    rintro (_|b|b) _
    · simp only [L]
      split
      · simp
      · exact mis_deg _ _
    · exact mis_deg _ _
    · exact mis_deg _ _
  · rw [Finset.forall_mem_image]
    rintro (_|b|b) _ u
    · simp only [L]
      split
      · simp [booleanEval]
      · rw [mis_bool]; split <;> simp
    · simp only [L,mis_bool]; split <;> simp
    · simp only [L,mis_bool]; split <;> simp
  · intro u
    rw [booleanEval_ramseyInput,Finset.forall_mem_image]
    have h₀ : booleanEval (L none) u = 0 ↔ x = y ∨ edge g x y ≠ u none := by
      by_cases h : x = y
      · simp [L,h,booleanEval]
      · cases hz : edge g x y <;> cases hu : u none <;> simp [L,h,mis_bool,hz,hu]
    by_cases h : edge g x y = u none <;>
      simp [h,Option.forall, Sum.forall, h₀, show ∀ b, L (some (.inl b)) = mis (some (i,b)) (x b) from
      fun _ => rfl, show ∀ b, L (some (.inr b)) = mis (some (j,b)) (y b) from fun _ => rfl,
      mis_bool,funext_iff]
    tauto

/-- The width test gives a proof with less than twice as many nodes
as there are original clauses. -/
theorem Unsat.short_equations {a p : ℕ} [Fact p.Prime] (F : Type) [Field F]
    [Algebra (ZMod p) F] [FiniteDimensional (ZMod p) F]
    (g : RG m) (hu : Unsat (simple g)) (ha : 1 ≤ a)
    (hw : 2*m+1 ≤ finrank (ZMod p) F * (p-1) * a) :
    ∃ n, n+1 ≤ 2 * Fintype.card (ClauseIndex m) ∧
      Nonempty (ResPC (ramseyInputs (Positions m) F g) a n) := by
  let P (z : ClauseIndex m) := ramseyInput (F:=F) g z.1.val.1 z.1.val.2 z.2.1 z.2.2
  let U := Finset.univ.image P
  have hh : (↑U : Set _) ⊆ ramseyInputs (Positions m) F g := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨_,_,z.1.property.ne,z.2.1,z.2.2,rfl⟩
  have hc (u : Assignment m) : ∃ q ∈ U, booleanEval q u = 1 := by
    have hv : ∃ C, IsInput (simple g) C ∧ ¬Sat u C := by
      by_contra! hs
      exact hu ⟨u,hs⟩
    obtain ⟨_,⟨i,j,hij,x,y,rfl⟩,hc⟩ := hv
    let z : ClauseIndex m := (⟨(i,j),hij⟩,x,y)
    refine ⟨P z,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    change booleanEval (ramseyInput (F:=F) g i j x y) u = 1
    rw [booleanEval_ramseyInput,ite_eq_left ((sat_clause g u i j x y).mp hc)]
  have he : ∀ q ∈ U, Encoded q a := by
    rw [show U = Finset.univ.image P from rfl,Finset.forall_mem_image]
    exact fun z _ => BitClause.encode ha hw (ramsey_bit_clause g _ _ _ _)
  obtain ⟨n,hn,π⟩ := ResPC.of_cover hh hc he
  exact ⟨n,hn.trans_le (Nat.mul_le_mul_left _ (Finset.card_image_le.trans
    (le_of_eq (Finset.card_univ)))),π⟩

end BinaryRamsey

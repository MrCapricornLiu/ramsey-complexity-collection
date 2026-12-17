module
public import Ramsey.Encoding.Defs

@[expose] public section

/-! # Restricting the inputs with a different encoding at each position

The two label tests examine names. The selector compares their images
under the two position maps. On the chosen prefix blocks both maps
agree with a single permutation of the vertex set.
-/

noncomputable section
open scoped Classical
open Function MvPolynomial BinaryRamsey
namespace Ramsey.Encoding

variable {a b m : ℕ} {F : Type} [Field F]

/-- When the two names designate the same physical vertex, matching
both names violates the input for either value of the selector. -/
theorem booleanEval_input (g : RG m) (L : Names m) (i j : Positions m)
    (x y : Vert m) (u : Assignment m) :
    booleanEval (input (F:=F) g L i j x y) u =
      if (fun k => u (some (i,k))) = x ∧ (fun k => u (some (j,k))) = y ∧
        (L i x = L j y ∨ edge g (L i x) (L j y) ≠ u none) then 1 else 0 := by
  rw [input,booleanEval_mul,booleanEval_mul,booleanEval_labelTest,
    booleanEval_labelTest,booleanEval_selector]
  by_cases hx : (fun k => u (some (i,k))) = x <;>
    by_cases hy : (fun k => u (some (j,k))) = y <;> simp [hx,hy]

/-- The tuple of physical vertices is obtained by applying the map at
each position to its own name. This tuple must be injective. -/
theorem satisfies_iff (F : Type) [Field F] (g : RG m) (L : Names m) (u : Assignment m) :
    (∀ q ∈ inputs F g L, booleanEval q u = 0) ↔
      MonoTuple g (fun i => L i (fun k => u (some (i,k)))) (u none) := by
  let x := fun i k => u (some (i,k))
  constructor
  · intro h
    have pair (i j : Positions m) (hij : i ≠ j) :
        L i (x i) ≠ L j (x j) ∧ edge g (L i (x i)) (L j (x j)) = u none := by
      have hp := h _ ⟨i,j,hij,x i,x j,rfl⟩
      simpa [booleanEval_input,x,not_or] using hp
    constructor
    · intro i j he
      by_contra hij
      exact (pair i j hij).1 he
    · exact fun i j hij => (pair i j hij).2
  · rintro ⟨hinj,hcolor⟩ _ ⟨i,j,hij,v,w,rfl⟩
    rw [booleanEval_input,ite_eq_right]
    rintro ⟨rfl,rfl,heq|hne⟩
    · exact hij (hinj heq)
    · exact hne (hcolor i j hij)

/-- Every position can name its prescribed physical vertex independently.
Thus the existence of a satisfying assignment is independent of L. -/
theorem sat_iff (F : Type) [Field F] (g : RG m) (L : Names m) :
    (∃ u : Assignment m, ∀ q ∈ inputs F g L, booleanEval q u = 0) ↔
      RamseyBad (Positions m) g := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,_,(satisfies_iff F g L u).mp hu⟩
  · rintro ⟨v,c,h⟩
    let u : Assignment m := fun z => z.elim c (fun t => (L t.1).symm (v t.1) t.2)
    refine ⟨u,(satisfies_iff F g L u).mpr ?_⟩
    change MonoTuple g (fun i => L i ((L i).symm (v i))) c
    simpa using h

variable {L : Names m} {v : Equiv.Perm (Vert m)}
  {e : Fin a ⊕ Fin b ≃ Fin m} {p : Positions m → Vert a}

theorem Compatible.agree (hc : Compatible L v e p) {i : Positions m} {x : Vert m}
    (hx : pref e x = p i) : L i x = v x := by
  have h := hc i (suf e x)
  rwa [embed_eq e p hx] at h

/-- On the selected blocks the entire input polynomial agrees, including
its test for a repeated vertex. -/
theorem Compatible.input_eq (hc : Compatible L v e p) (g : RG m)
    {i j : Positions m} {x y : Vert m} (hx : pref e x = p i) (hy : pref e y = p j) :
    input (F:=F) g L i j x y = ramseyInput (fun u w => g (v u) (v w)) i j x y := by
  rw [input,ramseyInput,hc.agree hx,hc.agree hy]
  by_cases h : x = y
  · simp [selector,h]
  · simp [selector,h,v.injective.ne h,edge]

/-- Off the selected blocks one label test becomes zero in both polynomials. -/
theorem Compatible.pin_eq (hc : Compatible L v e p) (g : RG m)
    (i j : Positions m) (x y : Vert m) :
    bind₁ (pin e p) (input (F:=F) g L i j x y) =
      bind₁ (pin e p) (ramseyInput (fun u w => g (v u) (v w)) i j x y) := by
  by_cases hx : pref e x = p i
  · by_cases hy : pref e y = p j
    · rw [hc.input_eq g hx hy]
    · simp only [input,ramseyInput,map_mul,pin_test,ite_eq_right hy,mul_zero,zero_mul]
  · simp only [input,ramseyInput,map_mul,pin_test,ite_eq_right hx,zero_mul]

/-- The same pinning map sends each input to zero or to one of the
forbidden pairs in the sampled block model. -/
theorem Compatible.pin_input (hc : Compatible L v e p) (hp : Injective p) (g : RG m)
    (q : MvPolynomial (Variable m) F) (hq : q ∈ inputs F g L) :
    bind₁ (pin e p) q = 0 ∨ bind₁ (pin e p) q ∈
      Ramsey.inputs (sampled (alwaysOn (Positions m))
        (restrictRows (embedLabel e p) (fun u w => g (v u) (v w)))) F := by
  obtain ⟨i,j,hij,x,y,rfl⟩ := hq
  rw [hc.pin_eq]
  exact Ramsey.pin_input e p hp _ _ ⟨i,j,hij,x,y,rfl⟩

theorem Compatible.restrict_pc (hc : Compatible L v e p) (hp : Injective p) (g : RG m)
    {d : ℕ} (π : PC (inputs F g L) d 1) :
    PC (Ramsey.inputs (sampled (alwaysOn (Positions m))
      (restrictRows (embedLabel e p) (fun u w => g (v u) (v w)))) F) d 1 :=
  pc_substitution (pin e p) (pin_leaf e p) (hc.pin_input hp g) π

end Ramsey.Encoding

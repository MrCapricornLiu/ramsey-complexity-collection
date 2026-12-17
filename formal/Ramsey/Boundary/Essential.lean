module
public import Ramsey.Boundary.Clusters
public import Ramsey.Article

/-! # Clause equations still need full degree over any field -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset BinaryRamsey
namespace Ramsey.Boundary

variable {m d : ℕ} {G : SimpleGraph (Vertex m)} {F : Type} [Field F]
  {C : Clause m} {f : Clause m → Assignment m → F}

theorem exists_falsifying (hc : IsInput G C) : ∃ a, ¬ Sat a C := by
  obtain ⟨g,rfl⟩ := representative G
  obtain ⟨i,j,hij,x,y,rfl⟩ := hc
  let a : Assignment m
    | none => !(edge g x y)
    | some (p,b) => if p = i then x b else y b
  refine ⟨a,(sat_clause _ _ _ _ _ _).mpr ⟨?_,?_,Or.inr ?_⟩⟩
  · funext b; simp [a]
  · funext b; simp [a,hij.ne']
  simp [a]

theorem same_on_vars (hc : IsInput G C) {a b : Assignment m}
    (ha : ¬ Sat a C) (hb : ¬ Sat b C) (z : Variable m) (hz : z ∈ vars C) :
    a z = b z := by
  obtain ⟨g,rfl⟩ := representative G
  obtain ⟨i,j,_,x,y,rfl⟩ := hc
  obtain ⟨a1,a2,ac⟩ := (sat_clause _ _ _ _ _ _).mp ha
  obtain ⟨b1,b2,bc⟩ := (sat_clause _ _ _ _ _ _).mp hb
  rcases z with _|⟨p,t⟩
  · have hxy := (selector_mem_vars _ _ _ _ _).mp hz
    have h1 := ac.resolve_left hxy
    have h2 := bc.resolve_left hxy
    revert h1 h2
    cases edge g x y <;> cases a none <;> cases b none <;> decide
  rcases (bit_mem_vars _ _ _ _ _ _ _).mp hz with rfl|rfl
  · exact congrFun (a1.trans b1.symm) t
  exact congrFun (a2.trans b2.symm) t

/-- A substitution on a nontrivial part of the support cannot leave
an original equation unchanged. -/
theorem essential (hf : Represents G f) (hc : IsInput G C)
    {V : Finset (Variable m)} (hh : Hits V C) (a : Assignment m) :
    ¬ ∀ b, f C (put V a b) = f C b := by
  intro he
  obtain ⟨x,hx⟩ := exists_falsifying hc
  obtain ⟨z,hz,hz'⟩ := hh
  let y := Function.update x z (!x z)
  have hy : Sat y C := by
    by_contra h
    have := same_on_vars hc hx h z hz'
    simp [y] at this
  have hput : put V a x = put V a y := by
    funext u
    by_cases hu : u = z
    · subst u; simp [put,hz]
    simp [put,y,hu]
  apply hx
  rw [← hf _ hc _,← he x,hput,he y,hf _ hc _]
  exact hy

theorem vars_le (hf : Represents G f) (hc : IsInput G C) (hd : f C ∈ rm F d) :
    (vars C).card ≤ d := by
  obtain ⟨x,hx⟩ := exists_falsifying hc
  have hn : f C ≠ 0 := by
    intro h
    exact hx ((hf _ hc _).mp (by simp [h]))
  let t := (vars C)ᶜ
  let g : {a // f C a ≠ 0} → (↥t → Bool) := fun a z => a.val z.val
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ vars C
    · exact same_on_vars hc (fun ha => a.property ((hf _ hc _).mpr ha))
        (fun hb => b.property ((hf _ hc _).mpr hb)) z hz
    exact congrFun h ⟨z,mem_compl.mpr hz⟩
  have hl := rm_distance hd hn
  simp only [← Nat.card_eq_fintype_card] at hl
  have hu := hl.trans (Nat.card_le_card_of_injective _ hg)
  simp only [Nat.card_eq_fintype_card] at hu
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,show t = (vars C)ᶜ from rfl,
      card_compl] at hu
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
  have := card_le_univ (vars C)
  omega

theorem degree_bound (hm : 1 ≤ m) (hf : Represents G f)
    (hd : ∀ C, IsInput G C → f C ∈ rm F d) : 2*m+1 ≤ d := by
  let i : Position m := ⟨0,by omega⟩
  let j : Position m := ⟨1,by omega⟩
  have hij : i < j := by exact Nat.zero_lt_one
  let x : Vertex m := fun _ => false
  let y : Vertex m := fun _ => true
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun h ⟨0,hm⟩)
  let C := clause G i j x y
  have hc : IsInput G C := ⟨i,j,hij,x,y,rfl⟩
  refine le_trans ?_ (vars_le hf hc (hd C hc))
  let g : Option (Bool × Fin m) → ↥(vars C)
    | none => ⟨none,(selector_mem_vars _ _ _ _ _).mpr hxy⟩
    | some (false,b) => ⟨some (i,b),(bit_mem_vars _ _ _ _ _ _ _).mpr (Or.inl rfl)⟩
    | some (true,b) => ⟨some (j,b),(bit_mem_vars _ _ _ _ _ _ _).mpr (Or.inr rfl)⟩
  have hg : Function.Injective g := by
    rintro (_|⟨(_|_),a⟩) (_|⟨(_|_),b⟩) <;> simp [g,hij.ne,hij.ne']
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective g hg

end Ramsey.Boundary

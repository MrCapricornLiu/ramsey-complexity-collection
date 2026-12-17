module
public import Ramsey.Channel.Russo

/-! # A binary code on a random erasure set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

abbrev K := ZMod 2
abbrev Code (I : Type) := Submodule K (I → K)

variable {I : Type}

def active (U : Code I) (i : I) := ∃ z ∈ U, z i ≠ 0

def short (C : Code I) (x : I → Bool) : Code I where
  carrier := {z | z ∈ C ∧ ∀ i, x i = false → z i = 0}
  zero_mem' := ⟨C.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun a b => ⟨C.add_mem a.1 b.1,fun i hi => by simp [a.2 i hi,b.2 i hi]⟩
  smul_mem' := fun c _ a => ⟨C.smul_mem c a.1,fun i hi => by simp [a.2 i hi]⟩

theorem short_le (C : Code I) (x : I → Bool) : short C x ≤ C := fun _ h => h.1

theorem short_mono (C : Code I) : Monotone (short C) := by
  intro x y h z hz
  refine ⟨hz.1,fun i hi => hz.2 i ?_⟩
  exact le_antisymm (by rw [← hi]; exact h i) (by cases x i <;> decide)

theorem short_false (C : Code I) : short C (fun _ => false) = ⊥ := by
  apply eq_bot_iff.mpr
  exact fun z hz => show z = 0 from funext fun i => hz.2 i rfl

theorem short_true (C : Code I) : short C (fun _ => true) = C :=
  le_antisymm (short_le _ _) fun _ h => ⟨h,fun _ he => False.elim ((by decide : true ≠ false) he)⟩

theorem active_mono {U V : Code I} (hu : U ≤ V) (i : I) :
    active U i → active V i := by
  rintro ⟨z,hz,he⟩
  exact ⟨z,hu hz,he⟩

section
variable [Fintype I]

def supp (U : Code I) : Finset I := univ.filter (active U)

theorem mem_supp {U : Code I} {i : I} : i ∈ supp U ↔ active U i :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem support_bound (U : Code I) : finrank K U ≤ (supp U).card := by
  let g : U →ₗ[K] (↥(supp U) → K) :=
    { toFun := fun z i => z.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    apply Subtype.ext
    funext i
    by_contra hn
    let a : supp U := ⟨i,mem_supp.mpr ⟨z.val,z.property,hn⟩⟩
    exact hn (congrFun hz a)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

def count (C : Code I) (x : I → Bool) : ℕ := finrank K (short C x)

theorem count_mono (C : Code I) : Monotone (count C) :=
  fun _ _ h => Submodule.finrank_mono (short_mono C h)

def level (C : Code I) (j : ℕ) (x : I → Bool) := decide (j ≤ count C x)

def block (C : Code I) := level C 1

theorem level_mono (C : Code I) (j : ℕ) : Monotone (level C j) := by
  intro x y hxy
  by_cases hx : j ≤ count C x
  · simp [level,hx,hx.trans (count_mono C hxy)]
  rw [level,decide_eq_false hx]
  cases level C j y <;> decide

theorem block_iff (C : Code I) (x : I → Bool) :
    block C x = true ↔ ∃ z ∈ C, z ≠ 0 ∧ ∀ i, x i = false → z i = 0 := by
  rw [block,level,decide_eq_true_eq,Nat.one_le_iff_ne_zero,count,Ne,Submodule.finrank_eq_zero]
  constructor
  · intro h
    by_contra! hn
    exact h (eq_bot_iff.mpr fun z hz => (show z = 0 from by
      by_contra he
      obtain ⟨i,hi,hz'⟩ := hn z hz.1 he
      exact hz' (hz.2 _ hi)))
  rintro ⟨z,hz,hn,hx⟩ he
  have h : z ∈ short C x := ⟨hz,hx⟩
  rw [he] at h
  exact hn h

end

section
variable [DecidableEq I]

theorem short_drop (C : Code I) (x : I → Bool) (i : I) (z : I → K) :
    z ∈ short C (update x i false) ↔ z ∈ short C x ∧ z i = 0 := by
  refine ⟨fun h => ⟨short_mono C (update_le x i false (by cases x i <;> decide)) h,
    h.2 _ (by simp)⟩,?_⟩
  rintro ⟨hz,hi⟩
  refine ⟨hz.1,fun j hj => ?_⟩
  by_cases e : j = i
  · rwa [e]
  exact hz.2 j (by simpa [e] using hj)

def extrinsic (C : Code I) (i : I) (x : I → Bool) : Bool :=
  decide (active (short C (update x i true)) i)

theorem extrinsic_mono (C : Code I) (i : I) : Monotone (extrinsic C i) := by
  intro x y hxy
  have h : update x i true ≤ update y i true := by
    intro j
    by_cases e : j=i
    · simp [e]
    simpa [e] using hxy j
  by_cases he : active (short C (update x i true)) i
  · simp [extrinsic,he,active_mono (short_mono C h) i he]
  rw [extrinsic,decide_eq_false he]
  cases extrinsic C i y <;> decide

end

end Ramsey.Channel

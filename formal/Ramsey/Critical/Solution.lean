module
public import Ramsey.Critical.Homogeneous
public import Ramsey.Critical.Board
public import Ramsey.Critical.Star

/-! # Linear excess above the minimum core in every binary Ramsey instance -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}
open BinaryRamsey Palette

variable {m : ℕ} {g : RG m} {R : Finset (Vert m)} {c : Bool}

def chooseBranch (c : Bool) (x : Positions m → Vert m) : Point (Variable m) :=
  fun z => z.elim c (Function.uncurry x)

theorem one_input (h : HSet g R c) (t : ClauseIndex m) :
    failure (Core.signed g t) ∘ chooseBranch c ∈ Board.Level (board id R) 2 := by
  let i := t.1.val.1
  let j := t.1.val.2
  let a := t.2.1
  let b := t.2.2
  have e (x : Positions m → Vert m) :
      (failure (Core.signed g t) ∘ chooseBranch c) x =
        if x i = a ∧ x j = b ∧ (a=b ∨ edge g a b ≠ c) then 1 else 0 := by
    rw [Function.comp_apply,failure,Core.signed_eq,booleanEval_ramseyInput]
    rfl
  have he : i ≠ j := t.1.property.ne
  refine part_le_ideal _ _ (S:={i,j}) (by simp [he]) ⟨?_,supported.box ?_⟩
  · intro x hx
    rw [e,ite_eq_right]
    rintro ⟨h₁,h₂,h₃⟩
    have hi : i ∈ ({i,j} : Finset (Positions m)) := by simp
    have hj : j ∈ ({i,j} : Finset (Positions m)) := by simp
    rw [← h₁,← h₂] at h₃
    have hne : x i ≠ x j := fun ha => he (hx.2 hi hj ha)
    exact h₃.elim hne (fun hn => hn (h _ (hx.1 _ hi) _ (hx.1 _ hj) hne))
  intro x y hxy
  rw [e,e,hxy i (by simp),hxy j (by simp)]

theorem on_branch (h : HSet g R c) (f : Func (Variable m))
    (hf : f ∈ span K (Core.inputs (Core.signed g))) :
    f ∘ chooseBranch c ∈ Board.Level (board id R) 2 := by
  refine Submodule.span_induction (p:=fun f _ =>
    f ∘ chooseBranch c ∈ Board.Level (board id R) 2) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨t,rfl⟩
    exact one_input h t
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ hh hh' => Submodule.add_mem _ hh hh'
  exact fun a _ _ hh => Submodule.smul_mem _ a hh

theorem gap {u t : ℕ} (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (ht : t ∈ Counts (Core.inputs (Core.signed g)) w) :
    16*u + m < 16*t + 4 := by
  obtain ⟨s,⟨B,T,hb,hc,rfl⟩,hs⟩ := lower ht
  have hr := rank_lower hu hb hc
  obtain ⟨d,L,hl,he⟩ := homogeneous g
  have := Board.tests (chooseBranch d) hc (fun f hf => on_branch he f (span_mono hb hf))
  omega

theorem full_width (g : RG m) (t : ClauseIndex m) : (Core.signed g t).card ≤ 2*m+1 := by
  have hc (i : Positions m) (x : Vert m) : (Core.bits i x).card ≤ m :=
    card_image_le.trans (by simp)
  have h : (Core.body t).card ≤ 2*m := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hc _ _) (hc _ _))
  unfold Core.signed
  split
  · omega
  exact (card_insert_le _ _).trans (by omega)

theorem ramsey : RamseyGoal := by
  intro m g h
  obtain ⟨u,hu,hu',_⟩ := Core.least_exists g h
  refine ⟨u,hu',fun _ _ ht => gap hu ht,fun w hw => ?_⟩
  have hv := short _ _ _ _ _ hu (fun i => (full_width g i).trans hw)
  simpa [Variable,Position] using hv

end Ramsey.Critical

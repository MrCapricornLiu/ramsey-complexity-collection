module
public import Ramsey.TreeUpper.Classify

/-! # Finding a colliding pair inside one nominal colour -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.TreeUpper
open Palette Palette.Maximum TreeProfile BinaryRamsey.Branch
open BinaryRamsey (Vertex Position)

variable {m : ℕ} {G : SimpleGraph (Vertex m)}
    {S : Finset (Variable m)} {a : Assignment m}

/-- One class per exceptional name and one for every ordinary name together. -/
theorem duplicate (E : Finset (Vertex m)) (P : Finset (Position m))
    (hP : E.card+1 < P.card) (a : Assignment m) :
    ∃ i ∈ P, ∃ j ∈ P, i < j ∧ slot E (label a i) = slot E (label a j) := by
  let U := insert none (E.image some)
  have hu : U.card < P.card := by
    have hc := card_insert_le (none : Option (Vertex m)) (E.image some)
    have ht : (E.image some).card ≤ E.card := card_image_le
    exact lt_of_le_of_lt (hc.trans (Nat.succ_le_succ ht)) hP
  have he (x : Vertex m) : slot E x ∈ U := by
    unfold slot
    split
    · exact mem_insert_of_mem (mem_image_of_mem some (by assumption))
    exact mem_insert_self _ _
  obtain ⟨i,hi,j,hj,hij,heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hu (f:=fun i => slot E (label a i)) (fun _ _ => he _)
  rcases lt_or_gt_of_ne hij with hij|hij
  · exact ⟨i,hi,j,hj,hij,heq⟩
  exact ⟨j,hj,i,hi,hij,heq.symm⟩

/-- Classify the rows in Q. The other rows of P have already been classified. -/
theorem rows (E : Finset (Vertex m)) (P Q : Finset (Position m)) (hP : E.card+1 < P.card)
    (bad : ∀ b, Fits S a b → ∀ i ∈ P, ∀ j ∈ P,
      slot E (label b i) = slot E (label b j) → ¬G.Adj (label b i) (label b j))
    (known : ∀ i ∈ P, i ∉ Q → Read E i S a) :
    Budget G S a ((1+m*E.card)^Q.card * 2^(2*m)) := by
  induction Q using Finset.induction_on generalizing S a with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    obtain ⟨i,hi,j,hj,hij,he⟩ := duplicate E P hP a
    apply Budget.pair i j hij
    intro b hb
    apply bad b hb i hi j hj
    rw [known i hi (notMem_empty _) b hb,known j hj (notMem_empty _) b hb,he]
  | @insert i Q hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine classify E i ?_
    intro T b hsub hread
    refine ih (fun c hc => bad c (hsub c hc)) ?_
    intro j hj hq
    by_cases h : j = i
    · exact h.symm ▸ hread
    have hu := known j hj (by simp [h,hq])
    intro c hc
    exact (hu c (hsub c hc)).trans (hu b (hsub b (fun _ _ => rfl))).symm

def terminal (m e : ℕ) := (1+m*e)^(e+2) * 2^(2*m)

theorem terminal_mono {e f : ℕ} (h : e ≤ f) : terminal m e ≤ terminal m f := by
  apply Nat.mul_le_mul_right
  have he := Nat.add_le_add_left (Nat.mul_le_mul_left m h) 1
  exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem end_rows (E : Finset (Vertex m)) (P : Finset (Position m))
    (hP : P.card = E.card+2)
    (bad : ∀ b, Fits S a b → ∀ i ∈ P, ∀ j ∈ P,
      slot E (label b i) = slot E (label b j) → ¬G.Adj (label b i) (label b j)) :
    Budget G S a (terminal m E.card) := by
  simpa only [terminal,hP] using rows E P P (by omega) bad (fun _ h hn => (hn h).elim)

end Ramsey.TreeUpper

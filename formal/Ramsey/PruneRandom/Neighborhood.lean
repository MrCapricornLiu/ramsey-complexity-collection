module
public import Ramsey.PruneRandom.Numbers
public import Ramsey.Signed.Neighbors

/-! # Simultaneous cancellation of signed stars -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.PruneRandom
open Signed Prune
open Guards (mark mark_of mark_not mark_nonneg mark_mono mark_union avg_product)

variable {r n t p : ℕ}

def word (ω : Bits r n) (i : Fin r) (A : Finset (Edge r)) (X : Side r n) (x : Fin n) :=
  ∏ e ∈ A, rowSign ω e (update X i x)

/-- One edge incident to i supplies the independent sign for each x.
Even the other factors are allowed to depend on x. -/
theorem toggles (i : Fin r) (A : Finset (Edge r)) (X : Side r n)
    (ha : ∃ e ∈ A, Touch i e) : Toggles (fun ω x => word ω i A X x) := by
  obtain ⟨e,he,ht⟩ := ha
  let key (x : Fin n) (f : Edge r) := xkey f (valPair f (update X i x))
  refine ⟨fun _ _ => by simp [word,rowSign,abs_prod],fun x =>
    ⟨bitFlip (key x e),?_,?_⟩⟩
  · intro ω
    exact spin_once A (key x) (key x e) ω he rfl
      (fun f _ h eq => h (xkey_eq.mp eq).1)
  · intro ω y hy
    apply spin_away A (key y) (key x e)
    intro f _ eq
    obtain ⟨rfl,h⟩ := xkey_eq.mp eq
    rcases ht with rfl | rfl
    · exact hy (by simpa [valPair] using congrArg Prod.fst h)
    · exact hy (by simpa [valPair] using congrArg Prod.snd h)

def Regular (ω : Bits r n) (t : ℕ) : Prop :=
  ∀ (i : Fin r) (A : Finset (Edge r)) (X : Side r n),
    (∃ e ∈ A, Touch i e) → |𝔼 x, word ω i A X x| ≤ (1/2:ℝ)^(5*t)

theorem word_tail [NeZero n] (s : Prune.Scale r n t p) (i : Fin r)
    (A : Finset (Edge r)) (X : Side r n) (ha : ∃ e ∈ A, Touch i e) :
    (𝔼 ω, mark ((1/2:ℝ)^(5*t) < |𝔼 x, word ω i A X x|)) ≤
      (1/(n:ℝ))^order t := by
  have h := avg_moment (toggles i A X ha) (2*order t)
  rw [Fintype.card_fin] at h
  apply le_of_mul_le_mul_right _ (show 0 < ((1/2:ℝ)^(5*t))^(2*(2*order t)) by positivity)
  refine ((even_markov (fun ω => 𝔼 x, word ω i A X x) (2*order t) _ (by positivity)).trans h).trans ?_
  rw [pow_mul,show 2*(2*order t) = 4*order t by omega,
    pow_mul ((1/2:ℝ)^(5*t)) 4,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (toggle_scale s) _

abbrev StarIndex (r n : ℕ) := Fin r × Finset (Edge r) × Side r n

theorem star_count (s : Prune.Scale r n t p) :
    Fintype.card (StarIndex r n) * 2^(t+1) ≤ n^order t := by
  have hn := n_two s
  have h₁ : r ≤ n^r := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)
  simp only [StarIndex,Edge,Side,Fintype.card_prod,Fintype.card_fin,Fintype.card_finset,
    Fintype.card_fun]
  calc
    _ ≤ n^r * (n^(r*r)*n^r) * n^(t+1) := by gcongr
    _ = n^(r+(r*r+r)+(t+1)) := by simp only [pow_add]
    _ ≤ n^order t := Nat.pow_le_pow_right (by omega) (order_large s)

theorem irregular [NeZero n] (s : Prune.Scale r n t p) :
    (𝔼 ω : Bits r n, mark (¬ Regular ω t)) ≤ (1/2:ℝ)^(t+1) := by
  let H (a : StarIndex r n) := ∃ e ∈ a.2.1, Touch a.1 e
  let E (a : StarIndex r n) (ω : Bits r n) :=
    H a ∧ (1/2:ℝ)^(5*t) < |𝔼 x, word ω a.1 a.2.1 a.2.2 x|
  have hp (a) : (𝔼 ω, mark (E a ω)) ≤ (1/(n:ℝ))^order t := by
    by_cases ha : H a
    · simpa [E,ha] using word_tail s a.1 a.2.1 a.2.2 ha
    · simp [E,ha]
  refine (mark_union _ E ?_ hp).trans ?_
  · intro ω h
    unfold Regular at h
    push Not at h
    obtain ⟨i,A,X,ha,hh⟩ := h
    exact ⟨(i,A,X),ha,hh⟩
  · have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    rw [one_div_pow,one_div_pow,mul_one_div,
      div_le_div_iff₀ (pow_pos hn _) (by positivity),one_mul]
    exact_mod_cast star_count s

end Ramsey.PruneRandom

module
public import Ramsey.Exposure.Allowance
public import Ramsey.Exposure.Transfer

/-! # A shield obtained by discarding forbidden vertices and exposing all witnessed pairs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {b : ℝ} {J S e : Site n} {x : Labels (Fin n) t r}

def forbidden (b : ℝ) (J : Site n) (x : Labels (Fin n) t r) : Prop :=
  1 ≤ J.card ∧ short t J.card ∧ first t r n J.card b < L J x

def discard (b : ℝ) (x : Labels (Fin n) t r) : Site n :=
  (univ.filter fun J => forbidden b J x).biUnion id

def witness (b : ℝ) (Q : Site n) (x : Labels (Fin n) t r) : Prop :=
  2 ≤ Q.card ∧ short t Q.card ∧ second t r n Q.card b < L Q x ∧
    ∀ J ⊆ Q, L J x ≤ first t r n J.card b

def reveal (b : ℝ) (x : Labels (Fin n) t r) : Finset (Site n) :=
  (univ.powersetCard 2).filter fun e => ∃ Q, e ⊆ Q ∧ witness b Q x

def shield (t r n : ℕ) (b : ℝ) : Shield t r n where
  expose := reveal b
  discard := discard b
  ok J x := L J x ≤ second t r n J.card b

theorem survives (hroot : L ∅ x ≤ two (b/4)) (hk : short t J.card)
    (hd : Disjoint J (discard b x)) : ∀ A ⊆ J, L A x ≤ first t r n A.card b := by
  intro A ha
  by_cases h : A.Nonempty
  · obtain ⟨i,hi⟩ := h
    by_contra! hbad
    have hf : forbidden b A x :=
      ⟨card_pos.mpr ⟨i,hi⟩, (show (A.card:ℝ) ≤ J.card by exact_mod_cast card_le_card ha).trans hk,
        hbad⟩
    exact disjoint_left.mp hd (ha hi)
      (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,hf⟩,hi⟩)
  rw [not_nonempty_iff_eq_empty.mp h]
  simpa only [first,card_empty,Nat.zero_sub,mul_zero,pow_zero,one_mul,mul_one] using hroot

theorem available (hroot : L ∅ x ≤ two (b/4)) (hk : short t J.card)
    (hd : Disjoint J (discard b x)) (he : e ∈ pairs J) (hn : e ∉ reveal b x) :
    L J x ≤ second t r n J.card b := by
  by_contra! h
  obtain ⟨hes,hc⟩ := mem_powersetCard.mp he
  have hl : 2 ≤ J.card := hc.ge.trans (card_le_card hes)
  exact hn (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
    J,hes,hl,hk,h,survives hroot hk hd⟩)

/-- No survival or exposure condition is needed to continue a history.
The old labels just need to certify a numerical bound. -/
def step (b : ℝ) (A Q : Site n) (x : Labels (Fin n) t r) : Prop :=
  L (Q ∩ A) x ≤ old n (Q ∩ A).card b ∧ second t r n Q.card b < L Q x

theorem step_dep {A Q : Site n} (x y : Labels (Fin n) t r)
    (h : ∀ i ∈ A ∪ Q, x i = y i) : step b A Q x ↔ step b A Q y := by
  have hq : ∀ i ∈ Q, x i = y i := fun i hi => h i (mem_union_right _ hi)
  unfold step
  rw [L_congr hq,L_congr (J:=Q ∩ A) (fun _ hi => hq _ (mem_inter.mp hi).1)]

end Ramsey.Exposure

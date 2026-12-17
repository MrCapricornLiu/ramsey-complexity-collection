module
public import Ramsey.Excess.Witness
public import Ramsey.FirstMoment

/-! # Joint selection of the data graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open Ramsey.Signed
open Ramsey.Slice (Hom)
namespace Ramsey.Excess

variable {r n a : ℕ} {V : Type} [LinearOrder V]

def turn (ω : V × V → Bool) (p : V × V) :=
  if p.1 < p.2 then xor (ω p) (ω (p.2,p.1)) else ω p

lemma involutive : Involutive (turn (V:=V)) := by
  intro ω
  funext p
  unfold turn
  by_cases h : p.1 < p.2
  · simp [h, not_lt_of_ge h.le]
  simp [h]

def changeBits (r n : ℕ) : Signed.Bits r n ≃ BitsGraph (Vertex r n) :=
  involutive.toPerm.trans (Equiv.curry _ _ _)

lemma turn_edge (ω : Signed.Bits r n) :
    Signed.graph ω = simple (changeBits r n ω) := by
  ext u v
  rw [simple_adj]
  change (u ≠ v ∧ ω (min u v,max u v) = true) ↔
    xor (turn ω (u,v)) (turn ω (v,u)) = true
  rcases lt_trichotomy u v with h|h|h
  · simp [turn,h,not_lt_of_ge h.le,h.ne,min_eq_left h.le,max_eq_right h.le]
  · subst u; simp [turn]
  · simp [turn,h,not_lt_of_ge h.le,h.ne',min_eq_right h.le,max_eq_left h.le]
    cases ω (u,v) <;> cases ω (v,u) <;> decide

omit [LinearOrder V] in
lemma small {k : ℕ} {g : BitsGraph V} (hg : ¬RamseyBad (Fin k) g) :
    ∀ T b, Hom (simple g).Adj T b → T.card ≤ k := by
  intro T b h
  by_contra! hn
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α:=Fin k) (β:=↥T) (by simpa using hn.le)
  let e := f.trans (Embedding.subtype (· ∈ T))
  refine hg ⟨e,b,e.injective,fun i j hij => ?_⟩
  exact Bool.eq_iff_iff.mpr (h _ (f i).property _ (f j).property (e.injective.ne hij))

lemma data_exists (ha : 1 ≤ a) (hv : Fintype.card (Vertex r (2^a)) ≤ 2^(2*a))
    (h : (𝔼 ω : Signed.Bits r (2^a), Guards.mark (¬Hard (Signed.graph ω))) < 1/4) :
    ∃ G : SimpleGraph (Vertex r (2^a)), Hard G ∧
      ∀ S b, Hom G.Adj S b → S.card ≤ 8*a := by
  let k := 8*a
  let bad := fun ω => RamseyBad (Fin k) (changeBits r (2^a) ω)
  have h' : (𝔼 ω, flag (bad ω)) ≤ 1/2 := by
    rw [Fintype.expect_equiv (changeBits r (2^a)) _ (fun g => flag (RamseyBad (Fin k) g))
      (fun _ => rfl)]
    refine (ramsey_first _ k).trans ?_
    have hv' : (Fintype.card (Vertex r (2^a)) : ℝ) ≤ 2^(2*a) := by exact_mod_cast hv
    have h₀ : 2+2*a*k ≤ k.choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide),
        Nat.mul_sub_left_distrib, Nat.mul_one]
      unfold k
      apply Nat.le_sub_of_add_le
      nlinarith
    rw [inv_pow, ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    grw [hv']
    rw [one_mul,← pow_mul]
    calc
      _ = (2:ℝ)^(2+2*a*k) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h₀
  by_contra! hn
  have cover (ω : Signed.Bits r (2^a)) :
      1 ≤ Guards.mark (¬Hard (Signed.graph ω)) + flag (bad ω) := by
    by_cases ho : Hard (Signed.graph ω)
    · have hb : bad ω := by
        by_contra hh
        obtain ⟨T,b,hT,ht⟩ := hn (Signed.graph ω) ho
        rw [turn_edge] at hT
        exact ht.not_ge (small hh _ _ hT)
      simp [hb,ho,flag]
    by_cases hb : bad ω <;> simp [hb,ho,flag]
  have hp := expect_le_expect (s:=univ) (fun ω _ => cover ω)
  rw [Fintype.expect_const,expect_add_distrib] at hp
  linarith

end Ramsey.Excess

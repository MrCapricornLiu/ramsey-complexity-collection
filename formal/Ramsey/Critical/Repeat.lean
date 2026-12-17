module
public import Ramsey.Critical.Restriction

/-! # A Hamming ball forces twice as many tests as board descent alone -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Critical
open Parity (K Func Space Point ProductProof V)

variable {σ : Type} {A : Set (Func σ)} {w n : ℕ}
open BinaryRamsey
open Parity (mul_V one_V)

variable {m : ℕ} {g : RG m} {R : Finset (Vert m)} {c : Bool}

theorem prod_degree {ι : Type} {P : ι → Func σ} (D : Finset ι)
    (h : ∀ i, P i ∈ V σ 2) : (∏ i ∈ D, (1 - P i)) ∈ V σ (2 * D.card) := by
  induction D using Finset.induction_on with
  | empty => rw [prod_empty]; exact one_V _ _
  | insert i D hi ih =>
    rw [card_insert_of_notMem hi,Nat.mul_succ,prod_insert hi,mul_comm (1 - P i)]
    exact mul_V ih ((V _ _).sub_mem (one_V _ _) (h i))

/-- The lower bound needs coverage only on the given ball. -/
theorem ball_lower {T : Finset (Func (Variable m))} {v : Vert m}
    (h : HSet g R c) (hv : v ∈ R)
    (hb : ∀ f ∈ T, f ∈ span K (Core.inputs (Core.signed g)))
    (ht : OnBall R v c T) : R.card ≤ 2 * T.card := by
  by_contra! hlt
  have hi (f : T) := on_pattern h v f.val (hb f.val f.property)
  unfold OnlyPairs at hi
  choose P hp h0 he using hi
  let F := ∏ f : T, (1 - P f)
  have hf : F ∈ V (Positions m) (2*T.card) := by
    simpa [F] using prod_degree univ hp
  have hz : F = 0 := by
    apply Palette.rm_ball hf (fun _ => true)
    intro z hz
    obtain ⟨x,hx⟩ := realize hv z (hz.trans_lt hlt)
    obtain ⟨p,hp,hp'⟩ := ht z x hx (hz.trans_lt hlt)
    let f : T := ⟨p,hp⟩
    have h1 : P f z = 1 := by
      rw [← he f z x hx]
      exact (show ∀ b : K, b ≠ 0 → b = 1 by decide) _ hp'
    unfold F
    rw [prod_apply]
    exact prod_eq_zero (mem_univ f) (by simp [h1])
  have h1 : F (fun _ => false) = 1 := by simp [F,prod_apply,h0]
  rw [hz] at h1
  exact zero_ne_one h1

theorem test_bound {B T : Finset (Func (Variable m))} (h : HSet g R c)
    (hb : (↑B : Set _) ⊆ Core.inputs (Core.signed g))
    (ht : Tests T (span K (↑B : Set (Func (Variable m))))) : R.card ≤ 2 * T.card := by
  by_cases hR : R.card = 0
  · omega
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hR)
  exact ball_lower h hv (fun f hf => span_mono hb (ht.1 f hf))
    (fun _ x _ _ => ht.2 (chooseBranch c x))

theorem size_bound {u t : ℕ} (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (ht : t ∈ Counts (Core.inputs (Core.signed g)) w) (h : HSet g R c) :
    4*u + R.card ≤ 4*t + 2 := by
  obtain ⟨s,⟨B,T,hb,hc,rfl⟩,hs⟩ := lower ht
  have hr := rank_lower hu hb hc
  have := test_bound h hb hc
  omega

theorem improved {u t : ℕ} (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (ht : t ∈ Counts (Core.inputs (Core.signed g)) w) :
    8*u + m < 8*t + 4 := by
  obtain ⟨_,_,hr,he⟩ := homogeneous g
  have := size_bound hu ht he
  omega

end Ramsey.Critical

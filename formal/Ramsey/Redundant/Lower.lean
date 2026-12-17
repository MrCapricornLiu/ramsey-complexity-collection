module
public import Ramsey.Redundant.Rank

/-! # An even triple and the two sharp lower bounds -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {n w t : ℕ}

def family (n : ℕ) := more (base n) (extra n)

def a₁ (n : ℕ) : Point (Var n) := pt false true (fun _ => false)
def a₂ (i : Fin n) : Point (Var n) := pt false true (once i)
def a₃ (n : ℕ) : Point (Var n) := pt true true (fun _ => false)

theorem value {z : K} {p : Prop} [Decidable p] (e : z ≠ 0 ↔ p) :
    z = if p then 1 else 0 := by
  split
  · exact (show ∀ a : K, a ≠ 0 → a = 1 by decide) z (e.mpr ‹p›)
  exact not_ne_iff.mp (mt e.mp ‹¬p›)

/-- Only D,T fail at the three points, in patterns 11,10,01. -/
theorem triple (i : Fin n) {f : Func (Var n)} (hf : f ∈ span K (Core.inputs (family n))) :
    f (a₁ n) = f (a₂ i) + f (a₃ n) := by
  refine Submodule.span_induction (p:=fun t _ => t (a₁ n) = t (a₂ i) + t (a₃ n))
    ?_ (by simp) ?_ ?_ hf
  · rintro _ ⟨(_|((j|j)|((_ | _)|p))),rfl⟩
    · change C n _ = C n _ + C n _
      simp [fun x => value (C_iff x),a₁,a₂,a₃]
    · change P j _ = P j _ + P j _
      simp [fun x => value (P_iff j x),a₁,a₂,a₃]
    · change R j _ = R j _ + R j _
      have hn : ¬ Single (fun _ => false) j := fun h => Bool.false_ne_true h.at_self
      simp [fun x => value (R_iff j x),a₁,a₂,a₃,hn]
    · change D n _ = D n _ + D n _
      simp [fun x => value (D_iff x),a₁,a₂,a₃]
    · change T n _ = T n _ + T n _
      have he : Nil (n:=n) (fun _ => false) := fun _ => rfl
      simp [fun x => value (T_iff x),a₁,a₂,a₃,(single_once i).nonempty,he]
    change E p _ = E p _ + E p _
    have hn : ¬ First (fun _ => false) p := fun h => Bool.false_ne_true h.1
    simp [fun x => value (E_iff p x),a₁,a₂,a₃,hn]
  · intro f g _ _ hf hg
    simp only [Pi.add_apply,hf,hg]
    abel
  intro a f _ hf
  simp [hf,mul_add]

theorem two (i : Fin n) {Z : Finset (Func (Var n))}
    (hz : Tests Z (span K (Core.inputs (family n)))) : 2 ≤ Z.card := by
  by_contra! he
  obtain ⟨f,hf,ha⟩ := hz.2 (a₁ n)
  have h (x) : f x ≠ 0 := by
    obtain ⟨g,hg,hx⟩ := hz.2 x
    rwa [card_le_one.mp (by omega : Z.card ≤ 1) f hf g hg]
  exact (show ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b+c by decide)
    _ _ _ ha (h _) (h _) (triple i (hz.1 f hf))

theorem base_lower (i : Fin n) (ht : t ∈ Cost (base n) w) :
    Fintype.card (Idx n) + n/2 ≤ t := by
  obtain ⟨_,⟨Y,Z,hy,hz,rfl⟩,hs⟩ := lower ht
  have hm := many (n:=n) (Z:=Z) ⟨fun _ h => span_mono hy (hz.1 _ h),hz.2⟩
  have hr := rank_lower (unique i).least.1 hy hz
  omega

theorem all_lower (hn : 4 ≤ n) (i : Fin n) (ht : t ∈ Cost (family n) w) :
    Fintype.card (Idx n) + 2 ≤ t := by
  obtain ⟨_,⟨Y,Z,hy,hz,rfl⟩,hs⟩ := lower ht
  have hu := unique i
  have hr := rank_lower hu.least.2 hy hz
  by_cases he : finrank K (span K (↑Y : Set (Func (Var n)))) ≤ Fintype.card (Idx n)
  · have eq := Submodule.eq_of_le_of_finrank_le (span_mono (hu.forced hy hz)) (he.trans hu.rank)
    have hm := many (Z:=Z) (n:=n) (by rwa [eq])
    omega
  have hm := two i (Z:=Z) ⟨fun _ h => span_mono hy (hz.1 _ h),hz.2⟩
  omega

end Ramsey.Redundant

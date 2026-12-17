module
public import Ramsey.FieldMultiplier

@[expose] public section

/-! # Semantic size for sums of indicators of common zero sets -/

noncomputable section
open scoped Classical
open Module
namespace Ramsey.Blocks

variable {ι β F : Type} [Field F]
  {A I : Space ι β F} {P f g : Cube ι β → F}
  {w s n t d D k : ℕ}

def indicator (A : Space ι β F) : Cube ι β → F :=
  fun x => if ∀ g ∈ A, g x = 0 then 1 else 0

/-- A list of indicators, reused across all lines. A starting line may
be any weakening of a single input. -/
structure SumProof (F : Type) [Field F] (Initial : Set (Cube ι β) → Prop) (w s n : ℕ) where
  atom : Fin s → Space ι β F
  bound : ∀ i, atom i ≤ layer ι β F w
  line : Fin n → Cube ι β → F
  shape : ∀ i, line i ∈ Submodule.span F (Set.range fun j => indicator (atom j))
  rule : ∀ i, Initial {x | line i x ≠ 0} ∨
    ∃ j k, j < i ∧ k < i ∧ ∀ x, line i x ≠ 0 → line j x ≠ 0 ∨ line k x ≠ 0
  root : ∃ i, line i = 1

variable [Fintype F]

theorem term_agree (hp : Approx A w t P) (he : f ∈ errors A P) : f*P = f*indicator A := by
  funext x
  by_cases h : ∀ g ∈ A, g x = 0
  · rw [Pi.mul_apply,Pi.mul_apply,indicator,ite_eq_left h,hp.2 x h]
  rw [Pi.mul_apply,Pi.mul_apply,indicator,ite_eq_right h,mul_zero]
  push Not at h
  obtain ⟨g,hg,hne⟩ := h
  by_cases hP : P x = 0
  · rw [hP,mul_zero]
  rw [errors_mem.mp he g hg x hP hne,zero_mul]

theorem sum_agree {B : Fin s → Space ι β F} {Q : Fin s → Cube ι β → F}
    (hp : ∀ i, Approx (B i) w t (Q i))
    (hf : f ∈ layer ι β F (t*w)) (he : ∀ i, f ∈ errors (B i) (Q i))
    (hg : g ∈ Submodule.span F (Set.range fun a => indicator (B a))) :
    f*g ∈ layer ι β F (Fintype.card F * (t*w)) := by
  refine Submodule.span_induction (p:=fun y _ =>
    f*y ∈ layer ι β F (Fintype.card F * (t*w))) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i,rfl⟩
    rw [← term_agree (hp i) (he i)]
    have hm : Fintype.card F * (t*w) = t*w + (Fintype.card F - 1)*(t*w) := by
      rw [← one_add_mul]
      congr 1
      have := Fintype.one_lt_card (α:=F)
      omega
    rw [hm]
    exact mul_layer hf (hp i).1
  · simp
  · intro u v _ _ hu hv
    rw [mul_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hu

private theorem power_mem (hI : Absorbs I D)
    (hg : g ∈ layer ι β F k) (hi : g ∈ I)
    (hd : (Fintype.card F - 1)*k ≤ D) :
    g^(Fintype.card F - 1) ∈ I := by
  have h : Fintype.card F - 1 = (Fintype.card F - 2) + 1 := by
    have := Fintype.one_lt_card (α:=F)
    omega
  rw [h,pow_succ']
  rw [h,Nat.succ_mul,add_comm] at hd
  exact hI hg (pow_layer hg _) hi hd

theorem semantic_pair (hI : Absorbs I D)
    {u v h : Cube ι β → F} (hu : u ∈ layer ι β F k) (hv : v ∈ layer ι β F k)
    (hh : h ∈ layer ι β F k) (hi : u ∈ I) (hj : v ∈ I)
    (hd : 2 * (Fintype.card F * k) ≤ D)
    (hc : ∀ x, h x ≠ 0 → u x ≠ 0 ∨ v x ≠ 0) : h ∈ I := by
  let r := Fintype.card F - 1
  have hdeg : r*k+k = Fintype.card F*k := by
    rw [← Nat.succ_mul]
    congr 1
    have := Fintype.one_lt_card (α:=F)
    unfold r
    omega
  have ht : r*k ≤ D := by omega
  have hu' := power_mem hI hu hi ht
  have hv' := power_mem hI hv hj ht
  have h₁ := hI (pow_layer hu r) hh hu' (by omega)
  have h₂ := hI (pow_layer hv r) hh hv' (by omega)
  have h₃ := hI (mul_layer (pow_layer hu r) hh) (pow_layer hv r) h₁ (by omega)
  have he : h = u^r*h + v^r*h - u^r*h*v^r := by
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    by_cases hx : h x = 0
    · simp [hx]
    rcases hc x hx with h | h
    · rw [show u x ^ r = 1 from FiniteField.pow_card_sub_one_eq_one _ h]
      ring
    · rw [show v x ^ r = 1 from FiniteField.pow_card_sub_one_eq_one _ h]
      ring
  exact he.symm ▸ I.sub_mem (I.add_mem h₁ h₂) h₃

variable {Initial : Set (Cube ι β) → Prop}

/-- Every leaf has one low-degree certificate in the obstruction. -/
def Certified (Initial : Set (Cube ι β) → Prop) (I : Space ι β F) (d : ℕ) : Prop :=
  ∀ L, Initial L → ∃ B ∈ I, B ∈ layer ι β F d ∧ ∀ x ∈ L, B x = 1

theorem simulate (π : SumProof F Initial w s n)
    (hI : Absorbs I D) (hinit : Certified Initial I d)
    (hw : d ≤ Fintype.card F * (t*w)) (hd : 2*(Fintype.card F * (Fintype.card F * (t*w))) ≤ D)
    (Q : Fin s → Cube ι β → F) (hp : ∀ i, Approx (π.atom i) w t (Q i))
    (hf : f ∈ layer ι β F (t*w)) (he : ∀ i, f ∈ errors (π.atom i) (Q i)) :
    f ∈ I := by
  let k := Fintype.card F * (t*w)
  have hk : k ≤ Fintype.card F * k := Nat.le_mul_of_pos_left k Fintype.card_pos
  change d ≤ k at hw
  change 2*(Fintype.card F*k) ≤ D at hd
  have hdeg (i : Fin n) : f * π.line i ∈ layer ι β F k := sum_agree hp hf he (π.shape i)
  have hall : ∀ i, f * π.line i ∈ I := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases π.rule i with h | ⟨j,l,hj,hl,hc⟩
      · obtain ⟨B,hb,hB,hx⟩ := hinit _ h
        have heq : B * (f * π.line i) = f * π.line i := by
          funext x
          by_cases hz : π.line i x = 0
          · simp [hz]
          · simp [hx x hz]
        exact heq ▸ hI hB (hdeg i) hb (by omega)
      · apply semantic_pair hI (hdeg j) (hdeg l) (hdeg i) (ih j hj) (ih l hl) hd
        intro x hx
        exact (hc _ (right_ne_zero_of_mul hx)).imp
          (mul_ne_zero (left_ne_zero_of_mul hx)) (mul_ne_zero (left_ne_zero_of_mul hx))
  obtain ⟨i,hi⟩ := π.root
  simpa [hi] using hall i

theorem size [Fintype ι] [Fintype β] {z : ℝ}
    (π : SumProof F Initial w s n) (hI : Absorbs I D)
    (hinit : Certified Initial I d) (hw : d ≤ Fintype.card F * (t*w))
    (hd : 2*(Fintype.card F * (Fintype.card F * (t*w))) ≤ D)
    (hw' : 1 ≤ w) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (ι × β) : ℝ) ≤ ↑(t*w))
    (hl : ∀ j ≤ t*w, (finrank F (layer ι β F j) : ℝ) / 2 ≤ qr (layer ι β F j) I) :
    Real.exp (z^w*t/2) ≤ 4 * (s:ℝ) := by
  by_contra! hs
  obtain ⟨P,hp,f,hf,hfi,he⟩ := common π.atom π.bound hw' hz hz' ht hl hs
  exact hfi (simulate π hI hinit hw hd P hp hf he)

end Ramsey.Blocks

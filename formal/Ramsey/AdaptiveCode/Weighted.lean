module
public import Ramsey.AdaptiveCode.WeightedGoal

/-! # A common multiplier for a filtered function algebra

The pairing argument of FieldRank uses pointwise vanishing on Ω. Each
sampled equation shifts the multiplier layer by one and costs q - 1
layers in the zero test. The final comparison uses only the weighted
sum of the surviving dimensions, with the ambient dimension as tail.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical
open Module
namespace Ramsey.AdaptiveCode
namespace Weighted

variable {Ω F : Type} [Field F] {L : Filtration F Ω}
  {A I : Submodule F (Ω → F)} {P f g : Ω → F}
  {s n t k D : ℕ} {z : ℝ}

theorem pow_mem (hg : g ∈ L.V k) (a : ℕ) : g ^ a ∈ L.V (a*k) := by
  induction a with
  | zero => simpa using L.one
  | succ a ih =>
    rw [pow_succ,Nat.succ_mul]
    exact L.mul ih hg

/-- Multipliers vanishing where both factors are nonzero. -/
def blind (P g : Ω → F) : Submodule F (Ω → F) where
  carrier := {f | ∀ x, P x ≠ 0 → g x ≠ 0 → f x = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb x hp hg => by simp [ha x hp hg,hb x hp hg]
  smul_mem' := fun c _ ha x hp hg => by simp [ha x hp hg]

def errors (A : Submodule F (Ω → F)) (P : Ω → F) : Submodule F (Ω → F) :=
  ⨅ u : A, blind P u.val

theorem errors_mem : f ∈ errors A P ↔ ∀ g ∈ A, ∀ x, P x ≠ 0 → g x ≠ 0 → f x = 0 := by
  rw [errors,Submodule.mem_iInf]
  exact ⟨fun h g hg => h ⟨g,hg⟩,fun h g => h _ g.property⟩

theorem errors_step (A : Submodule F (Ω → F)) (P Q : Ω → F) :
    errors A P ≤ errors A (P*Q) := by
  intro f hf
  exact errors_mem.mpr (fun g hg x hp => errors_mem.mp hf g hg x (left_ne_zero_of_mul hp))

def times (q : Ω → F) : (Ω → F) →ₗ[F] (Ω → F) := LinearMap.mul F _ q

private theorem split (R N B : Submodule F (Ω → F)) :
    qr R (N ⊓ B) = qr R N + qr (R ⊓ N) B := by
  unfold qr
  rw [inf_assoc]
  ring

section Pairing
variable [Fintype Ω]

private theorem pair (R : Submodule F (Ω → F)) (P g q : Ω → F) :
    qr R (blind P g) ≤ qr R ((blind P g).comap (times q)) +
      qr R ((blind P g).comap (times (q+g))) := by
  apply le_trans _ (qr_inf_le _ _ _)
  apply qr_antitone
  intro f hf x hp hg
  have h₁ : q x * f x = 0 := (show q*f ∈ blind P g from hf.1) x hp hg
  have h₂ : (q x + g x) * f x = 0 := (show (q+g)*f ∈ blind P g from hf.2) x hp hg
  rw [add_mul,h₁,zero_add] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left hg

variable [Fintype F]

private theorem average (R : Submodule F (Ω → F)) (P : Ω → F) (u : A) :
    qr R (blind P u.val) ≤ 2 * (𝔼 q : A, qr R ((blind P u.val).comap (times q.val))) := by
  let m := fun q : A => qr R ((blind P u.val).comap (times q.val))
  have h : qr R (blind P u.val) ≤ (𝔼 q : A, (m q + m (q + u))) :=
    Finset.le_expect Finset.univ_nonempty fun q _ => pair R P u.val q.val
  have he : (𝔼 q : A, m (q + u)) = 𝔼 q : A, m q :=
    Fintype.expect_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
  rw [Finset.expect_add_distrib,he,← two_mul] at h
  exact h

private theorem list_bound (R A : Submodule F (Ω → F)) (P : Ω → F) (T : Finset A) :
    qr R (⨅ g ∈ T, blind P g.val) ≤
      2 * (𝔼 q : A, qr R ((⨅ g ∈ T, blind P g.val).comap (times q.val))) := by
  induction T using Finset.induction_on generalizing R with
  | empty =>
    have he : (⨅ g ∈ (∅ : Finset A), blind P g.val) = ⊤ := by simp
    rw [he,qr_eq_zero_of_le le_top]
    exact mul_nonneg (by norm_num) (Finset.expect_nonneg (fun _ _ => qr_nonneg _ _))
  | @insert u T _ ih =>
    rw [Finset.iInf_insert,split]
    apply (add_le_add (average R P u) (ih (R ⊓ blind P u.val))).trans
    rw [← mul_add,← Finset.expect_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.expect_le_expect
    intro q _
    rw [Submodule.comap_inf,split]
    apply add_le_add le_rfl
    apply qr_mono
    intro f hf
    refine ⟨hf.1,?_⟩
    change q.val * f ∈ blind P u.val
    intro x hp hu
    simp [hf.2 x hp hu]

theorem rank_pairing (R A : Submodule F (Ω → F)) (P : Ω → F) :
    qr R (errors A P) ≤ 2 * (𝔼 q : A, qr R ((errors A P).comap (times q.val))) := by
  simpa [errors] using list_bound R A P Finset.univ

/-- A zero test of a function on the entire domain. -/
def test (q : Ω → F) : Ω → F := 1 - q ^ (Fintype.card F - 1)

omit [Fintype Ω] in
theorem test_zero (q : Ω → F) (x : Ω) (h : q x = 0) : test q x = 1 := by
  have hn : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  simp [test,h,hn]

omit [Fintype Ω] in
theorem test_nonzero (q : Ω → F) (x : Ω) (h : q x ≠ 0) : test q x = 0 := by
  simp [test, FiniteField.pow_card_sub_one_eq_one _ h]

/-- On the next layer, imposing a single sampled equation frees at
least the rank already detected after multiplying by that equation. -/
theorem gain (ha : A ≤ L.V 1) (P : Ω → F) (q : A) :
    qr (L.V k) ((errors A P).comap (times q.val)) ≤
      qr (L.V (k+1)) (errors A P) - qr (L.V (k+1)) (errors A (P * test q.val)) := by
  have h : L.V (k+1) ⊓ errors A P ≤ errors A (P * test q.val) :=
    inf_le_of_right_le (errors_step A P _)
  rw [← qr_inf_eq_sub h,qr_comap]
  apply qr_mono
  rintro _ ⟨x,hx,rfl⟩
  change q.val * x ∈ _
  refine ⟨?_,errors_mem.mpr ?_⟩
  · rw [mul_comm]
    exact L.mul hx (ha q.property)
  · intro g hg u hp _
    have he : q.val u = 0 := by_contra fun hn =>
      right_ne_zero_of_mul hp (test_nonzero _ _ hn)
    simp [he]

theorem mean_drop (ha : A ≤ L.V 1) (P : Ω → F) (k : ℕ) :
    (𝔼 q : A, qr (L.V (k+1)) (errors A (P * test q.val))) ≤
      qr (L.V (k+1)) (errors A P) - qr (L.V k) (errors A P) / 2 := by
  have h₁ := rank_pairing (L.V k) A P
  have h₂ := Finset.expect_le_expect (s := Finset.univ)
    (fun q : A => fun _ => gain (k:=k) ha P q)
  rw [Finset.expect_sub_distrib,Fintype.expect_const] at h₂
  linarith

end Pairing

/-- The one-step shift misses only the last term of the geometric sum. -/
private theorem telescope (hz : 0 ≤ z) {u v : ℕ → ℝ} (h₀ : v 0 ≤ u 0)
    (h : ∀ k < t, v (k+1) ≤ u (k+1) - u k/2) :
    weight t z v ≤ (1-z/2) * weight t z u + z/2 * (z^t * u t) := by
  have step (k : ℕ) (w : ℕ → ℝ) :
      weight (k+1) z w = weight k z w + z^(k+1) * w (k+1) := by
    rw [weight,weight,Finset.sum_range_succ]
  induction t with
  | zero =>
    simp [weight]
    linarith
  | succ t ih =>
    have hh := ih (fun k hk => h k (by omega))
    have he := mul_le_mul_of_nonneg_left (h t (by omega)) (pow_nonneg hz (t+1))
    rw [step,step,pow_succ]
    rw [pow_succ] at he
    linarith

section Multiplier
variable [Fintype Ω]

theorem mass_one [Nonempty Ω] (L : Filtration F Ω) (hz : 0 ≤ z) (t : ℕ) :
    1 ≤ L.mass t z := by
  have h : ¬ L.V 0 ≤ ⊥ :=
    fun h => one_ne_zero (show (1 : Ω → F) = 0 from h L.one)
  have h₀ : (1 : ℝ) ≤ finrank F (L.V 0) :=
    (one_le_qr_of_not_le h).trans (qr_le_finrank _ _)
  calc
    _ ≤ z^0 * (finrank F (L.V 0) : ℝ) := by simpa using h₀
    _ ≤ L.mass t z := Finset.single_le_sum
      (f := fun j => z^j * (finrank F (L.V j) : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos t))

variable [Fintype F]

theorem next_factor (hA : A ≤ L.V 1) (P : Ω → F) (hz : 0 ≤ z) (t : ℕ) :
    ∃ q : A, L.live (errors A (P * test q.val)) t z ≤
      (1-z/2)*L.live (errors A P) t z + z/2 * (z^t * (Fintype.card Ω : ℝ)) := by
  let v := fun k : ℕ => 𝔼 q : A, qr (L.V k) (errors A (P * test q.val))
  let u := fun k : ℕ => qr (L.V k) (errors A P)
  have h₀ : v 0 ≤ u 0 := Finset.expect_le Finset.univ_nonempty
    (fun q _ => qr_antitone _ (errors_step A P _))
  have h₁ : ∀ k < t, v (k+1) ≤ u (k+1) - u k / 2 := fun k _ => mean_drop hA P k
  have hdim : finrank F (L.V t) ≤ Fintype.card Ω := by
    simpa only [finrank_pi] using (L.V t).finrank_le
  have h₂ : z^t * u t ≤ z^t * (Fintype.card Ω : ℝ) :=
    mul_le_mul_of_nonneg_left ((qr_le_finrank _ _).trans (Nat.cast_le.mpr hdim))
      (pow_nonneg hz _)
  have h₃ : (𝔼 q : A, L.live (errors A (P * test q.val)) t z) ≤
      (1-z/2)*L.live (errors A P) t z + z/2 * (z^t * (Fintype.card Ω : ℝ)) := by
    have h := (telescope hz h₀ h₁).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ z/2)) _)
    unfold Filtration.live weight
    unfold weight v u at h
    rw [Finset.expect_sum_comm]
    simp_rw [← Finset.mul_expect]
    exact h
  obtain ⟨q, _, hq⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h₃
  exact ⟨q,hq⟩

/-- The approximant equals one on the common zero set. -/
def Good (L : Filtration F Ω) (A : Submodule F (Ω → F)) (t : ℕ) (P : Ω → F) : Prop :=
  P ∈ L.V ((Fintype.card F - 1)*t) ∧ ∀ x, (∀ g ∈ A, g x = 0) → P x = 1

theorem iterate (hA : A ≤ L.V 1) (hz : 0 ≤ z) (hz' : z ≤ 1/4) (a t : ℕ) :
    ∃ P : Ω → F, Good L A a P ∧ L.live (errors A P) t z ≤
      (1-z/2)^a * L.mass t z + z^t * (Fintype.card Ω : ℝ) := by
  induction a with
  | zero =>
    refine ⟨1,⟨by simpa using L.one,fun _ _ => rfl⟩,?_⟩
    rw [pow_zero,one_mul]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    unfold Filtration.live Filtration.mass weight
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (qr_le_finrank (L.V j) (errors A 1)) (pow_nonneg hz j)
  | succ a ih =>
    obtain ⟨P,hp,hb⟩ := ih
    obtain ⟨q,hq⟩ := next_factor hA P hz t
    refine ⟨P * test q.val,⟨?_,?_⟩,?_⟩
    · rw [Nat.mul_succ]
      refine L.mul hp.1 (Submodule.sub_mem _ (L.mono (Nat.zero_le _) L.one) ?_)
      simpa only [mul_one] using pow_mem (hA q.property) (Fintype.card F - 1)
    · intro x hx
      rw [Pi.mul_apply,hp.2 x hx,test_zero _ _ (hx _ q.property),mul_one]
    · rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-z/2)]

variable [Nonempty Ω]

theorem small_risk (hA : A ≤ L.V 1) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : z^t * (Fintype.card Ω : ℝ) ≤ Real.exp (-(z*t)/2)) :
    ∃ P : Ω → F, Good L A t P ∧ L.live (errors A P) t z ≤
      2*Real.exp (-(z*t)/2) * L.mass t z := by
  obtain ⟨P,hp,h⟩ := iterate hA hz.le hz' t t
  have hm := mass_one L hz.le t
  have hx : (1-z/2)^t ≤ Real.exp (-(z*t)/2) := by
    rw [show -(z * (t:ℝ)) / 2 = t * (-(z/2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(z/2))]) _
  refine ⟨P,hp,h.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ L.mass t z by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(z*t)/2)).le
  linarith

/-- If the family is small, the weighted live mass leaves a common
multiplier outside the obstruction. No individual layer lower bound
is needed. -/
theorem common (A : Fin s → Submodule F (Ω → F))
    (hA : ∀ i, A i ≤ L.V 1) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : z^t * (Fintype.card Ω : ℝ) ≤ Real.exp (-(z*t)/2))
    (hl : L.mass t z / 2 ≤ L.live I t z)
    (hs : 4 * (s:ℝ) < Real.exp (z*t/2)) :
    ∃ P : Fin s → Ω → F, (∀ i, Good L (A i) t (P i)) ∧
      ∃ f ∈ L.V t, f ∉ I ∧ ∀ i, f ∈ errors (A i) (P i) := by
  choose P hp hc using fun i => small_risk (hA i) hz hz' ht
  refine ⟨P,hp,?_⟩
  by_contra hn
  have hh : ∀ k ≤ t, L.V k ⊓ (⨅ i, errors (A i) (P i)) ≤ I := by
    intro k hk f hf
    exact by_contra fun hfi =>
      hn ⟨f,L.mono hk hf.1,hfi,(Submodule.mem_iInf _).mp hf.2⟩
  have hm : L.live I t z ≤ ∑ i, L.live (errors (A i) (P i)) t z := by
    unfold Filtration.live weight
    rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_le_sum
    intro k hk
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply qr_le_sum Finset.univ (fun i => errors (A i) (P i))
    simpa using hh k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have htotal := (hl.trans hm).trans (Finset.sum_le_sum fun i _ => hc i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  have hpos := lt_of_lt_of_le zero_lt_one (mass_one L hz.le t)
  have hs' : 4 * (s:ℝ) * Real.exp (-(z*t)/2) < 1 := by
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hs
  linarith [mul_lt_mul_of_pos_right hs' hpos]

end Multiplier

section Simulation
variable [Fintype F]

theorem term_agree (hp : Good L A t P) (he : f ∈ errors A P) : f*P = f*atom A := by
  funext x
  by_cases h : ∀ g ∈ A, g x = 0
  · rw [Pi.mul_apply,Pi.mul_apply,atom,ite_eq_left h,hp.2 x h]
  rw [Pi.mul_apply,Pi.mul_apply,atom,ite_eq_right h,mul_zero]
  push Not at h
  obtain ⟨g,hg,hne⟩ := h
  by_cases hP : P x = 0
  · rw [hP,mul_zero]
  rw [errors_mem.mp he g hg x hP hne,zero_mul]

theorem sum_agree {B : Fin s → Submodule F (Ω → F)} {Q : Fin s → Ω → F}
    (hp : ∀ i, Good L (B i) t (Q i))
    (hf : f ∈ L.V t) (he : ∀ i, f ∈ errors (B i) (Q i))
    (hg : g ∈ Submodule.span F (Set.range fun a => atom (B a))) :
    f*g ∈ L.V (Fintype.card F * t) := by
  refine Submodule.span_induction (p:=fun y _ =>
    f*y ∈ L.V (Fintype.card F * t)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i,rfl⟩
    rw [← term_agree (hp i) (he i)]
    have hm : Fintype.card F * t = t + (Fintype.card F - 1)*t := by
      rw [← one_add_mul]
      congr 1
      have := Fintype.one_lt_card (α:=F)
      omega
    rw [hm]
    exact L.mul hf (hp i).1
  · simp
  · intro u v _ _ hu hv
    rw [mul_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hu

private theorem power_mem (hI : L.Stable I D)
    (hg : g ∈ L.V k) (hi : g ∈ I)
    (hd : (Fintype.card F - 1)*k ≤ D) :
    g^(Fintype.card F - 1) ∈ I := by
  have h : Fintype.card F - 1 = (Fintype.card F - 2) + 1 := by
    have := Fintype.one_lt_card (α:=F)
    omega
  rw [h,pow_succ']
  rw [h,Nat.succ_mul,add_comm] at hd
  exact hI hg (pow_mem hg _) hi hd

theorem semantic_pair (hI : L.Stable I D)
    {u v h : Ω → F} (hu : u ∈ L.V k) (hv : v ∈ L.V k)
    (hh : h ∈ L.V k) (hi : u ∈ I) (hj : v ∈ I)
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
  have h₁ := hI (pow_mem hu r) hh hu' (by omega)
  have h₂ := hI (pow_mem hv r) hh hv' (by omega)
  have h₃ := hI (L.mul (pow_mem hu r) hh) (pow_mem hv r) h₁ (by omega)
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

variable {Input : Set Ω → Prop}

/-- After multiplication, every line lies in the prescribed layer.
Induction on the support rule then places the root in I. -/
theorem simulate (π : SumDerivation L Input s n)
    (hI : L.Stable I (2 * (Fintype.card F * (Fintype.card F * t))))
    (hinit : ∀ S, Input S → ∀ f ∈ L.V (Fintype.card F * t),
      (∀ x, f x ≠ 0 → x ∈ S) → f ∈ I)
    (Q : Fin s → Ω → F) (hp : ∀ i, Good L (π.family i) t (Q i))
    (hf : f ∈ L.V t) (he : ∀ i, f ∈ errors (π.family i) (Q i)) :
    f ∈ I := by
  have hdeg (i : Fin n) : f * π.line i ∈ L.V (Fintype.card F * t) :=
    sum_agree hp hf he (π.shape i)
  have hall : ∀ i, f * π.line i ∈ I := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases π.rule i with h | ⟨j,l,hj,hl,hc⟩
      · exact hinit _ h _ (hdeg i) (fun _ hx => right_ne_zero_of_mul hx)
      · apply semantic_pair hI (hdeg j) (hdeg l) (hdeg i) (ih j hj) (ih l hl) le_rfl
        intro x hx
        exact (hc _ (right_ne_zero_of_mul hx)).imp
          (mul_ne_zero (left_ne_zero_of_mul hx)) (mul_ne_zero (left_ne_zero_of_mul hx))
  obtain ⟨i,hi⟩ := π.root
  simpa [hi] using hall i

end Simulation
end Weighted

theorem weighted : WeightedGoal := by
  intro Ω F _ _ _ _ L I Input s n t z hz hz' ht hl hI hinit π
  by_contra! hs
  obtain ⟨P,hp,f,hf,hfi,he⟩ := Weighted.common π.family π.bound hz hz' ht hl hs
  exact hfi (Weighted.simulate π hI hinit P hp hf he)

end Ramsey.AdaptiveCode

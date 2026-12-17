module
public import Ramsey.FieldLayer

@[expose] public section

/-! # Removing errors over arbitrary finite fields

Here errors must vanish pointwise. The union of two translates of
the nonzero locus of q covers every point at which g is nonzero.
This avoids an idempotence assumption on the values of g.
-/

noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Blocks

variable {ι β F : Type} [Field F]
  {A I R : Space ι β F} {P f g : Cube ι β → F}

def blind (P g : Cube ι β → F) : Space ι β F where
  carrier := {f | ∀ x, P x ≠ 0 → g x ≠ 0 → f x = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb x hp hg => by simp [ha x hp hg,hb x hp hg]
  smul_mem' := fun c _ ha x hp hg => by simp [ha x hp hg]

def errors (A : Space ι β F) (P : Cube ι β → F) : Space ι β F :=
  ⨅ u : A, blind P u.val

theorem errors_mem : f ∈ errors A P ↔ ∀ g ∈ A, ∀ x, P x ≠ 0 → g x ≠ 0 → f x = 0 := by
  rw [errors,Submodule.mem_iInf]
  exact ⟨fun h g hg => h ⟨g,hg⟩,fun h g => h _ g.property⟩

theorem errors_step (A : Space ι β F) (P Q : Cube ι β → F) :
    errors A P ≤ errors A (P*Q) := by
  intro f hf
  exact errors_mem.mpr (fun g hg x hp => errors_mem.mp hf g hg x (left_ne_zero_of_mul hp))

def times (q : Cube ι β → F) : (Cube ι β → F) →ₗ[F] (Cube ι β → F) := LinearMap.mul F _ q

private theorem split (R N B : Space ι β F) :
    qr R (N ⊓ B) = qr R N + qr (R ⊓ N) B := by
  unfold qr
  rw [inf_assoc]
  ring

variable [Fintype ι] [Fintype β]

private theorem pair (R : Space ι β F) (P g q : Cube ι β → F) :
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

private theorem average (R : Space ι β F) (P : Cube ι β → F) (u : A) :
    qr R (blind P u.val) ≤ 2 * (𝔼 q : A, qr R ((blind P u.val).comap (times q.val))) := by
  let m := fun q : A => qr R ((blind P u.val).comap (times q.val))
  have h : qr R (blind P u.val) ≤ (𝔼 q : A, (m q + m (q + u))) :=
    Finset.le_expect Finset.univ_nonempty fun q _ => pair R P u.val q.val
  have he : (𝔼 q : A, m (q + u)) = 𝔼 q : A, m q :=
    Fintype.expect_equiv (Equiv.addRight u) _ _ (fun _ => rfl)
  rw [Finset.expect_add_distrib,he,← two_mul] at h
  exact h

private theorem list_bound (R A : Space ι β F) (P : Cube ι β → F) (T : Finset A) :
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

theorem rank_pairing (R A : Space ι β F) (P : Cube ι β → F) :
    qr R (errors A P) ≤ 2 * (𝔼 q : A, qr R ((errors A P).comap (times q.val))) := by
  simpa [errors] using list_bound R A P Finset.univ

/-- A zero test of a function on the entire block cube. -/
def test (q : Cube ι β → F) : Cube ι β → F := 1 - q ^ (Fintype.card F - 1)

omit [Fintype ι] [Fintype β] in
theorem test_zero (q : Cube ι β → F) (x : Cube ι β) (h : q x = 0) : test q x = 1 := by
  have hn : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  simp [test,h,hn]

omit [Fintype ι] [Fintype β] in
theorem test_nonzero (q : Cube ι β → F) (x : Cube ι β) (h : q x ≠ 0) : test q x = 0 := by
  simp [test, FiniteField.pow_card_sub_one_eq_one _ h]

def cost (A : Space ι β F) (P : Cube ι β → F) (k : ℕ) : ℝ :=
  qr (layer ι β F k) (errors A P)

theorem gain {w k : ℕ} (ha : A ≤ layer ι β F w) (P : Cube ι β → F) (q : A) :
    qr (layer ι β F k) ((errors A P).comap (times q.val)) ≤
      cost A P (k+w) - cost A (P * test q.val) (k+w) := by
  have h : layer ι β F (k+w) ⊓ errors A P ≤ errors A (P * test q.val) :=
    inf_le_of_right_le (errors_step A P _)
  unfold cost
  rw [← qr_inf_eq_sub h,qr_comap]
  apply qr_mono
  rintro _ ⟨x,hx,rfl⟩
  change q.val * x ∈ _
  refine ⟨?_,errors_mem.mpr ?_⟩
  · rw [mul_comm]
    exact mul_layer hx (ha q.property)
  · intro g hg u hp _
    have he : q.val u = 0 := by_contra fun hn =>
      right_ne_zero_of_mul hp (test_nonzero _ _ hn)
    simp [he]

theorem mean_drop {w : ℕ} (ha : A ≤ layer ι β F w) (P : Cube ι β → F) (k : ℕ) :
    (𝔼 q : A, cost A (P * test q.val) (k+w)) ≤ cost A P (k+w) - cost A P k / 2 := by
  have h₁ := rank_pairing (layer ι β F k) A P
  have h₂ := Finset.expect_le_expect (s := Finset.univ)
    (fun q : A => fun _ => gain (k:=k) ha P q)
  rw [Finset.expect_sub_distrib,Fintype.expect_const] at h₂
  change cost A P k ≤ _ at h₁
  linarith

end Ramsey.Blocks

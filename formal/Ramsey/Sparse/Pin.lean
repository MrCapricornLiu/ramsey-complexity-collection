module
public import Ramsey.Sparse.Model
public import Ramsey.SingleZero

@[expose] public section

/-! # Pinning coordinates modulo a stable subspace

Substitution by bits preserves the degree filtration. A multiplier that
enforces the pinned coordinates also enforces the substitution on the
whole degree layer, provided the sum of the two degrees fits the budget.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey.Sparse

variable {σ F : Type} [Field F] {J : Submodule F (Func σ F)} {D a t : ℕ}
  {M f : Func σ F} {S : Finset σ} {x : Point σ}

theorem pin_low (S : Finset σ) (x : Point σ) (hf : f ∈ Low σ F a) :
    pin S x f ∈ Low σ F a := by
  obtain ⟨P,hP,rfl⟩ := hf
  let φ : σ → MvPolynomial σ F := fun i =>
    if i ∈ S then (if x i then 1 else 0) else X i
  have hd (i) : (φ i).totalDegree ≤ 1 := by
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [φ,hi,hx]
  refine ⟨bind₁ φ P,(totalDegree_bind₁_le φ hd P).trans hP,?_⟩
  funext y
  let ev := fun i => if y i then (1 : F) else 0
  have he : (fun i => aeval ev (φ i)) =
      fun i => if (if i ∈ S then x i else y i) then (1 : F) else 0 := by
    funext i
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [φ,hi,hx,ev]
  change aeval ev (bind₁ φ P) =
    aeval (fun i => if (if i ∈ S then x i else y i) then (1 : F) else 0) P
  rw [aeval_bind₁,he]

private theorem pin_mul_low (hM : M ∈ Low σ F t) (hf : f ∈ Low σ F a) :
    M * f ∈ Low σ F (t+a) := by
  obtain ⟨P,hP,rfl⟩ := hM
  obtain ⟨Q,hQ,rfl⟩ := hf
  exact ⟨P*Q,(totalDegree_mul _ _).trans (Nat.add_le_add hP hQ),
    funext (booleanEval_mul P Q)⟩

private theorem pin_bit_congr (hh : ∀ i ∈ S, M * (bit F i - value F (x i)) ∈ J)
    (i : σ) : M * (bit F i - pin S x (bit F i)) ∈ J := by
  by_cases hi : i ∈ S
  · have he : pin S x (bit F i) = value F (x i) := by
      funext y
      cases hx : x i <;> simp [bit,pin,value,hi,hx]
    rw [he]
    exact hh i hi
  · have he : pin S x (bit F i) = bit F i := by
      funext y
      simp [bit,pin,hi]
    rw [he,sub_self,mul_zero]
    exact J.zero_mem

private theorem pin_monomial_congr (hJ : Stable J D) (hM : M ∈ Low σ F t)
    (hh : ∀ i ∈ S, M * (bit F i - value F (x i)) ∈ J)
    (T : Finset σ) (hd : t + T.card ≤ D) :
    M * (bitMon F T - pin S x (bitMon F T)) ∈ J := by
  induction T using Finset.induction_on with
  | empty =>
    have he : pin S x (bitMon F ∅) = bitMon F (∅ : Finset σ) := by
      funext y
      simp [pin,bitMon]
    rw [he,sub_self,mul_zero]
    exact J.zero_mem
  | @insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hd
    have hb : bit F i ∈ Low σ F 1 :=
      ⟨X i,by simp,by funext y; simp [booleanEval,bit]⟩
    have hg : bitMon F T ∈ Low σ F T.card := by
      refine ⟨∏ z ∈ T, X z,(totalDegree_finsetProd _ _).trans (by simp),?_⟩
      funext y
      simp [booleanEval,bitMon]
    have hb' := pin_low S x hb
    have hg' := pin_low S x hg
    have h₁ := hJ (pin_mul_low hM ((Low σ F 1).sub_mem hb hb')) hg
      (pin_bit_congr hh i) (by omega)
    have h₂ := hJ (pin_mul_low hM ((Low σ F T.card).sub_mem hg hg')) hb'
      (ih (by omega)) (by omega)
    have he : bitMon F (insert i T) = bit F i * bitMon F T := by
      funext y
      simp [bitMon,bit,Finset.prod_insert hi]
    rw [he]
    change M * (bit F i * bitMon F T - pin S x (bit F i) * pin S x (bitMon F T)) ∈ J
    convert J.add_mem h₁ h₂ using 1
    ring

/-- Lift the coordinate equations to a low-degree function under the same multiplier. -/
theorem pin_congr (hJ : Stable J D) (hM : M ∈ Low σ F t)
    (hh : ∀ i ∈ S, M * (bit F i - value F (x i)) ∈ J)
    (hf : f ∈ Low σ F a) (hd : t + a ≤ D) : M * (f - pin S x f) ∈ J := by
  obtain ⟨P,hP,rfl⟩ := hf
  refine Submodule.span_induction (p:=fun g _ => M * (g - pin S x g) ∈ J)
    ?_ ?_ ?_ ?_ (booleanEval_mem_rm P hP)
  · rintro _ ⟨T,hT,rfl⟩
    exact pin_monomial_congr hJ hM hh T (by omega)
  · change M * (0 - 0) ∈ J
    simp
  · intro g k _ _ hg hk
    change M * (g + k - (pin S x g + pin S x k)) ∈ J
    rw [add_sub_add_comm,mul_add]
    exact J.add_mem hg hk
  · intro c g _ hg
    change M * (c • g - c • pin S x g) ∈ J
    rw [← smul_sub,mul_smul_comm]
    exact J.smul_mem c hg

end Ramsey.Sparse

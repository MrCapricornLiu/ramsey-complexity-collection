module
public import Ramsey.CubeBasis
public import Ramsey.CountBlocks

@[expose] public section

/-! # Low-degree arrays over an arbitrary field on a block cube -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial Finset Module
namespace Ramsey.Blocks

abbrev Cube (ι β : Type) := ι → β → Bool
abbrev Space (ι β F : Type) [Field F] := Submodule F (Cube ι β → F)

/-- The space of functions admitting formal representatives of degree ≤ j. -/
def layer (ι β F : Type) [Field F] (j : ℕ) : Space ι β F where
  carrier := {f | ∃ p : MvPolynomial (ι × β) F, p.totalDegree ≤ j ∧ peval p = f}
  zero_mem' := ⟨0,by simp,by ext; simp [peval]⟩
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),by ext; simp [peval]⟩
  smul_mem' := by
    rintro c _ ⟨p,hp,rfl⟩
    exact ⟨c • p,(totalDegree_smul_le _ _).trans hp,by ext; simp [peval,smul_eq_C_mul]⟩

variable {ι β F : Type} [Field F] {j k a b t r D : ℕ}
  {f g : Cube ι β → F} {I : Space ι β F}

theorem one_layer : (1 : Cube ι β → F) ∈ layer ι β F j :=
  ⟨1,by simp,by ext; simp [peval]⟩

theorem layer_mono (h : j ≤ k) : layer ι β F j ≤ layer ι β F k := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.trans h,rfl⟩

theorem mul_layer (hf : f ∈ layer ι β F a) (hg : g ∈ layer ι β F b) :
    f*g ∈ layer ι β F (a+b) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add hp hq),by ext; simp [peval]⟩

theorem pow_layer (hf : f ∈ layer ι β F a) (d : ℕ) :
    f^d ∈ layer ι β F (d*a) := by
  obtain ⟨p,hp,rfl⟩ := hf
  exact ⟨p^d,(totalDegree_pow _ _).trans (Nat.mul_le_mul_left d hp),by ext; simp [peval]⟩

theorem mon_layer {s : Finset (ι × β)} (h : s.card ≤ j) : arrayMon F s ∈ layer ι β F j := by
  refine ⟨∏ z ∈ s, X z, (totalDegree_finsetProd _ _).trans ?_,?_⟩
  · simpa using h
  · funext a
    simp [peval,arrayMon,bitMon,Function.uncurry]
    rfl

theorem span_layer {S : Finset (Finset (ι × β))} (h : ∀ s ∈ S, s.card ≤ j) :
    arraySpan F S ≤ layer ι β F j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact mon_layer (h _ s.property)

variable [Fintype ι] [Fintype β]

theorem layer_eq (ι β F : Type) [Field F] [Fintype ι] [Fintype β] (j : ℕ) :
    layer ι β F j = arraySpan F (Parity.smallSupports ι β j) := by
  apply le_antisymm _ (span_layer fun _ h => (mem_filter.mp h).2)
  rintro _ ⟨p,hp,rfl⟩
  have hexpand : peval p = ∑ e ∈ p.support, peval (monomial e (p.coeff e)) := by
    funext a
    rw [Finset.sum_apply]
    unfold peval
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hexpand]
  refine Submodule.sum_mem _ fun e he => ?_
  have hs : e.support.card ≤ j := calc
    _ = ∑ _z ∈ e.support, (1:ℕ) := by simp
    _ ≤ e.sum (fun _ n => n) := sum_le_sum fun z hz =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
    _ ≤ _ := (le_totalDegree he).trans hp
  have hm : peval (monomial e (p.coeff e)) = p.coeff e • arrayMon F e.support := by
    funext a
    rw [peval,eval_monomial,Pi.smul_apply,smul_eq_mul]
    congr 1
    unfold Finsupp.prod arrayMon bitMon
    refine Finset.prod_congr rfl fun z hz => ?_
    have hn := Finsupp.mem_support_iff.mp hz
    cases ha : a z.1 z.2 <;> simp [Function.uncurry,ha,hn]
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨e.support,by simp [hs]⟩,rfl⟩)

theorem layer_dim (ι β F : Type) [Field F] [Fintype ι] [Fintype β] (j : ℕ) :
    finrank F (layer ι β F j) = (Parity.smallSupports ι β j).card := by
  rw [layer_eq,array_dim]

variable [DecidableEq ι] [DecidableEq β] {G : Family ι (β → Bool)}

/-- At least half the entire degree layer survives, in every characteristic. -/
theorem half_layer (hb : 512 ≤ Fintype.card β) (hk : Fintype.card ι ≤ Fintype.card β^2)
    (hj : 2^64*j ≤ Fintype.card ι * Fintype.card β)
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F (Fintype.card β/32)) G S) :
    (finrank F (layer ι β F j) : ℝ) / 2 ≤
      qr (layer ι β F j) (idealSpace (rm F (Fintype.card β/32)) G r) := by
  have hl : arraySpan F (Parity.goodSupports ι β j) ≤ layer ι β F j :=
    span_layer fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
  refine le_trans ?_ (qr_mono _ hl)
  rw [array_qr F (S:=Parity.goodSupports ι β j) hg (fun _ h => (mem_filter.mp h).2), layer_dim, div_le_iff₀ (by norm_num)]
  rw [mul_comm]
  exact_mod_cast Parity.good_at_least_half ι β hb hk hj

/-- Closure used in semantic inferences. No algebra structure on a quotient is assumed. -/
def Absorbs (I : Space ι β F) (D : ℕ) : Prop :=
  ∀ {a b : ℕ} {f g : Cube ι β → F}, f ∈ layer ι β F a → g ∈ layer ι β F b →
    f ∈ I → a+b ≤ D → f*g ∈ I

omit [DecidableEq β] in
private theorem absorb_mon (hr : 1 ≤ r) (hd : D < r*(t+1))
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F t) G S)
    (hf : f ∈ layer ι β F a) (hi : f ∈ idealSpace (rm F t) G (r-1))
    (s : Finset (ι × β)) (hs : a+s.card ≤ D) :
    f*arrayMon F s ∈ idealSpace (rm F t) G (r-1) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : arrayMon F (∅ : Finset (ι × β)) = 1 := by ext; simp [arrayMon,bitMon]
    rwa [h,mul_one]
  | @insert z s hz ih =>
    have h : f * arrayMon F (insert z s) =
        gate z.1 (fun x : β → Bool => if x z.2 then 1 else 0) (f * arrayMon F s) := by
      funext u
      cases h : u z.1 z.2 <;> simp [arrayMon, bitMon, Finset.prod_insert hz, gate_apply, Function.uncurry,h]
    have h' := hs
    rw [card_insert_of_notMem hz] at h'
    apply descend (fun S (hS : S.card = (r-1)+1) => hg S (by omega))
    refine ⟨by rw [h]; exact gate_ideal _ (ih (by omega)),?_⟩
    obtain ⟨p,hp,he⟩ := mul_layer hf (mon_layer (le_refl (insert z s).card))
    rw [← he]
    exact peval_width ((hp.trans hs).trans_lt hd)

omit [DecidableEq β] in
theorem ideal_absorbs (hr : 1 ≤ r) (hd : D < r*(t+1))
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F t) G S) :
    Absorbs (idealSpace (rm F t) G (r-1)) D := by
  intro a b f g hf hgi hi ha
  rw [layer_eq] at hgi
  refine Submodule.span_induction (p:=fun u _ => f*u ∈ idealSpace (rm F t) G (r-1))
    ?_ ?_ ?_ ?_ hgi
  · rintro _ ⟨s,rfl⟩
    exact absorb_mon hr hd hg hf hi _ ((Nat.add_le_add_left (mem_filter.mp s.property).2 a).trans ha)
  · simp
  · intro u v _ _ hu hv
    rw [mul_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hu

end Ramsey.Blocks

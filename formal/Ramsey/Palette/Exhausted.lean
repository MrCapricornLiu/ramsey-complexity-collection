module
public import Ramsey.Palette.Rectangle

@[expose] public section
/-! # Detection when deleting one position exhausts the colours -/

noncomputable section
open Function
open scoped Classical
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S T J : Finset ι} {R B : Finset C} {c : C}
variable {i j : ι} {f : Arr ι X F}

/-- The code realizes all functions on the fibre of colour `c`. -/
def FullAt (σ : X → C) (U : Submodule F (X → F)) (c : C) : Prop :=
  ∀ f : X → F, ∃ u ∈ U, ∀ x, σ x = c → u x = f x

/-- The other positions fix the colour of the remaining position. -/
private theorem forced_colour (hj : j ∈ T) (hr : R.card = T.card)
    {x : ι → X} {v w : X} (hv : (board σ R).K T (update x j v))
    (hw : (board σ R).K T (update x j w)) : σ v = σ w := by
  have him : T.image (σ ∘ update x j v) = R :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hv.1)
      (by rw [Finset.card_image_of_injOn hv.2, hr])
  have hmem : σ w ∈ T.image (σ ∘ update x j v) := by
    rw [him]
    simpa using hw.1 j hj
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hmem
  by_cases hkj : k = j
  · subst k
    simpa using he
  exact False.elim (hkj (hw.2 hk hj (by simpa [hkj] using he)))

/-- Strip off the values on all legal lines with a full fibre at `j`. -/
private theorem fit_full_lines [Nonempty X] (hj : j ∈ T) (hr : R.card = T.card)
    (f : Arr ι X F) :
    ∃ g ∈ low U j, ∀ x, (board σ R).K T x →
      g x = if FullAt σ U (σ (x j)) then f x else 0 := by
  have hline (x : ι → X) : ∃ u ∈ U, ∀ v, (board σ R).K T (update x j v) →
      u v = if FullAt σ U (σ v) then f (update x j v) else 0 := by
    by_cases hex : ∃ w, (board σ R).K T (update x j w) ∧ FullAt σ U (σ w)
    · obtain ⟨w,hw,hfull⟩ := hex
      obtain ⟨u,hu,he⟩ := hfull (fun v => f (update x j v))
      refine ⟨u,hu,fun v hv => ?_⟩
      have heq := forced_colour hj hr hv hw
      rw [heq, ite_eq_left hfull]
      exact he _ heq
    exact ⟨0, U.zero_mem, fun v hv => (ite_eq_right (fun h => hex ⟨v,hv,h⟩)).symm⟩
  choose u hu he using hline
  let v₀ := Classical.arbitrary X
  refine ⟨fun x => u (update x j v₀) (x j), ?_, fun x hx => ?_⟩
  · intro x
    simp only [update_idem, update_self]
    exact hu _
  simpa only [update_idem, update_eq_self] using
    he (update x j v₀) (x j) (by rwa [update_idem, update_eq_self])

private theorem cover_full [Nonempty X] (hj : J ⊆ T) (hr : R.card = T.card)
    (hf : ∀ x, (board σ R).K T x → (∀ j ∈ J, ¬FullAt σ U (σ (x j))) → f x = 0) :
    f ∈ mix U (board σ R) T J := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    exact (show vanish F ((board σ R).K T) ≤ mix U (board σ R) T ∅ from le_sup_left)
      (fun x hx => hf x hx (by simp))
  | @insert j J _ ih =>
    obtain ⟨g,hg,he⟩ := fit_full_lines (U := U) (σ := σ) (hj (Finset.mem_insert_self j J)) hr f
    have hrem : f - g ∈ mix U (board σ R) T J := by
      apply ih (fun _ hk => hj (Finset.mem_insert_of_mem hk))
      intro x hx hbad
      rw [Pi.sub_apply, he x hx]
      split
      · exact sub_self _
      · rename_i hn
        rw [sub_zero]
        apply hf x hx
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hn
        exact hbad k hk
    rw [mix, lows_insert, sup_left_comm]
    exact Submodule.mem_sup.mpr ⟨_,hg,_,hrem,by abel⟩

omit [DecidableEq ι] [DecidableEq C] in
/-- A non-full fibre admits a linear test supported on that fibre which
annihilates the code and takes some function to the constant one. -/
private theorem fibre_test (hn : ¬FullAt σ U c) :
    ∃ b : X → F, ∃ A : (X → F) →ₗ[F] (X → F), A b = 1 ∧
      (∀ u ∈ U, A u = 0) ∧
      ∀ g h : X → F, (∀ x, σ x = c → g x = h x) → A g = A h := by
  obtain ⟨b,hb⟩ := not_forall.mp hn
  let L := LinearMap.funLeft F F (Subtype.val : {x // σ x = c} → X)
  let V := U.map L
  have hne : V.mkQ (L b) ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro h
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp h
    exact hb ⟨u,hu,fun x hx => congrFun he ⟨x,hx⟩⟩
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one F hne
  refine ⟨b, ((ℓ.comp V.mkQ).comp L).smulRight (1 : X → F), ?_, ?_, ?_⟩
  · simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, hℓ, one_smul]
  · intro u hu
    have hz : V.mkQ (L u) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr
      (Submodule.mem_map_of_mem hu)
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, hz, map_zero, zero_smul]
  intro g h he
  have he' : L g = L h := funext fun x => he x.1 x.2
  simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, he']

omit [DecidableEq C] in
/-- A product of test functions on non-full fibres cannot agree with a
sum of low terms on the corresponding rectangle. -/
private theorem obstruct_rectangle [Fintype X] (a : ι → C) (hy : ∃ y, σ ∘ y = a)
    (hb : ∀ j ∈ J, ¬FullAt σ U (a j)) :
    ∃ f : Arr ι X F, (∀ i ∉ J, ∀ x v, f (update x i v) = f x) ∧
      ∀ g ∈ lows U J, (∀ x, σ ∘ x = a → f x = g x) → False := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨1, fun _ _ _ _ => rfl, fun g hg he => ?_⟩
    have hg' : g = 0 := by simpa [lows] using hg
    subst g
    obtain ⟨y,hy⟩ := hy
    exact one_ne_zero (he y hy)
  | @insert j J hj ih =>
    obtain ⟨f,hf,hobs⟩ := ih (fun _ hk => hb _ (Finset.mem_insert_of_mem hk))
    obtain ⟨b,A,hb',hU,hA⟩ := fibre_test (hb j (Finset.mem_insert_self j J))
    refine ⟨gate j b f, ?_, ?_⟩
    · intro i hi x v
      obtain ⟨hij,hi⟩ : i ≠ j ∧ i ∉ J := by simpa using hi
      rw [gate_apply, update_of_ne hij.symm, hf i hi, gate_apply]
    intro g hg he
    rw [lows_insert] at hg
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hg
    apply hobs _ (along_lows A hj hq)
    intro x hx
    have he' : A (f x • b) = A (fun v => (p + q) (update x j v)) := by
      apply hA
      intro v hv
      have hx' : σ ∘ update x j v = a := by
        funext k
        by_cases hkj : k = j
        · subst k
          simpa using hv
        simpa [hkj] using congrFun hx k
      rw [← he _ hx', gate_apply, update_self, hf _ hj, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hsum : f x = along j A (p + q) x := by
      rw [along_apply, ← he', map_smul, hb', Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [map_add, Pi.add_apply, along_apply, hU _ (hp x), Pi.zero_apply, zero_add] at hsum
    exact hsum

/-- Prescribe the set of colours on the distinguished positions. -/
private theorem assign_subset [Nonempty C] (hj : J ⊆ T) (hr : R.card = T.card)
    (hbr : B ⊆ R) (hb : B.card = J.card) :
    ∃ a : ι → C, (∀ j ∈ T, a j ∈ R) ∧ Set.InjOn a ↑T ∧ ∀ j ∈ J, a j ∈ B := by
  obtain ⟨b,hb',hbi⟩ := assign J B hb.symm
  obtain ⟨d,hd,hdi⟩ := assign (T \ J) (R \ B)
    (by rw [Finset.card_sdiff_of_subset hj, Finset.card_sdiff_of_subset hbr, hr, hb])
  let a := fun j => if j ∈ J then b j else d j
  have ha (j) (hj' : j ∈ J) : a j ∈ B := by simpa [a,hj'] using hb' j hj'
  have ha' (j) (ht : j ∈ T) (hn : j ∉ J) : a j ∈ R \ B := by
    simpa [a,hn] using hd j (Finset.mem_sdiff.mpr ⟨ht,hn⟩)
  refine ⟨a, ?_, ?_, ha⟩
  · intro j ht
    by_cases hj' : j ∈ J
    · exact hbr (ha j hj')
    exact (Finset.mem_sdiff.mp (ha' j ht hj')).1
  intro j ht k ht' he
  by_cases hj' : j ∈ J <;> by_cases hk : k ∈ J
  · exact hbi hj' hk (by simpa [a,hj',hk] using he)
  · exact False.elim ((Finset.mem_sdiff.mp (ha' k ht' hk)).2 (he ▸ ha j hj'))
  · exact False.elim ((Finset.mem_sdiff.mp (ha' j ht hj')).2 (he.symm ▸ ha k hk))
  exact hdi (Finset.mem_sdiff.mpr ⟨ht,hj'⟩) (Finset.mem_sdiff.mpr ⟨ht',hk⟩)
    (by simpa [a,hj',hk] using he)

/-- With one colour per remaining position, detection holds exactly when
every legal tuple must use a full fibre at some distinguished position. -/
theorem Rich.exhausted [Fintype X] [Nonempty X] (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (hi : i ∈ S) (hj : J ⊆ S.erase i) (hr : R.card = (S.erase i).card) :
    Detects U (board σ R) S i J ↔ (R.filter (fun c => ¬FullAt σ U c)).card < J.card := by
  constructor
  · intro hd
    by_contra! hbad
    obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq hbad
    have hbr : B ⊆ R := hB.trans (Finset.filter_subset _ _)
    let _ : Nonempty C := ⟨σ (Classical.arbitrary X)⟩
    obtain ⟨a,ha,ha',haJ⟩ := assign_subset hj hr hbr hcard
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice (fun j : ι => h.surjective hu (a j))
    obtain ⟨f,hf,hobs⟩ := obstruct_rectangle (U := U) (σ := σ) (J := J) a ⟨y,funext hy⟩
      (fun j hj' => (Finset.mem_filter.mp (hB (haJ j hj'))).2)
    have hl : f ∈ low U i := by
      intro x
      have he := hf i (fun hi' => Finset.notMem_erase _ _ (hj hi'))
      simp only [he]
      simpa [Pi.smul_def] using U.smul_mem (f x) hu
    have hv : f ∈ vanish F ((board σ R).K S) := by
      intro x hx
      have hs : S.image (σ ∘ x) ⊆ R := Finset.image_subset_iff.mpr hx.1
      have hle := Finset.card_le_card hs
      rw [Finset.card_image_of_injOn hx.2, hr] at hle
      exact False.elim ((Finset.card_erase_lt_of_mem hi).not_ge hle)
    have hm : f ∈ mix U (board σ R) S J :=
      (show vanish F _ ≤ mix U (board σ R) S J from le_sup_left) hv
    obtain ⟨p,hp,g,hg,he⟩ := Submodule.mem_sup.mp (hd ⟨hl,hm⟩)
    apply hobs _ hg
    intro x hx
    have hk : (board σ R).K (S.erase i) x := by
      change (∀ j ∈ S.erase i, (σ ∘ x) j ∈ R) ∧ Set.InjOn (σ ∘ x) ↑(S.erase i)
      rw [hx]
      exact ⟨ha,ha'⟩
    rw [← he, Pi.add_apply, hp x hk, zero_add]
  intro hb f _
  apply cover_full hj hr
  intro x hx hbad
  have hs : J.image (σ ∘ x) ⊆ R.filter (fun c => ¬FullAt σ U c) :=
    Finset.image_subset_iff.mpr fun j hj' =>
      Finset.mem_filter.mpr ⟨hx.1 j (hj hj'), hbad j hj'⟩
  have hle := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn (hx.2.mono hj)] at hle
  exact False.elim (hb.not_ge hle)

end Ramsey.Palette

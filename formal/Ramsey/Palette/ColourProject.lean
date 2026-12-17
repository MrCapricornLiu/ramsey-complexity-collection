module
public import Ramsey.Palette.Rectangle

@[expose] public section
/-! # Projecting detection to the board of colours -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [Field F]

/-- The code of constant functions. -/
def plain (C F : Type) [Field F] : Submodule F (C → F) where
  carrier := {f | ∀ c d, f c = f d}
  add_mem' := fun hf hg c d => congrArg₂ (· + ·) (hf c d) (hg c d)
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun b _ hf c d => congrArg (b • ·) (hf c d)

theorem plain_mem (f : C → F) : f ∈ plain C F ↔ ∀ c d, f c = f d := Iff.rfl

theorem plain_one (C F : Type) [Field F] : (1 : C → F) ∈ plain C F := fun _ _ => rfl

variable [DecidableEq ι] {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {i : ι}

private def colourPull (σ : X → C) : Arr ι C F →ₗ[F] Arr ι X F :=
  LinearMap.funLeft F F (fun x => σ ∘ x)

private theorem colourPull_low (σ : X → C) (hu : (1 : X → F) ∈ U) {f : Arr ι C F}
    (hf : f ∈ low (plain C F) i) : colourPull σ f ∈ low U i := by
  intro x
  have he : (fun v => colourPull σ f (update x i v)) = f (σ ∘ x) • (1 : X → F) := by
    funext v
    change f (σ ∘ update x i v) = _
    rw [comp_update, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (hf (σ ∘ x) (σ v) ((σ ∘ x) i)).trans (congrArg f (update_eq_self i _))
  rw [he]
  exact U.smul_mem _ hu

private theorem map_mix {V : Submodule F (C → F)} {G : Family ι X} {H : Family ι C}
    (P : Arr ι X F →ₗ[F] Arr ι C F)
    (hv : ∀ g ∈ vanish F (G.K S), P g ∈ vanish F (H.K S))
    (hl : ∀ j ∈ J, ∀ g ∈ low U j, P g ∈ low V j)
    {f : Arr ι X F} (hf : f ∈ mix U G S J) : P f ∈ mix V H S J := by
  have hle : lows U J ≤ (lows V J).comap P :=
    iSup₂_le fun j hj g hg => low_le_lows V hj (hl j hj g hg)
  obtain ⟨g,hg,p,hp,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, hv _ hg, _, hle hp, rfl⟩

variable [DecidableEq C] [Fintype X] [Nonempty X]

/-- Each fibre reproduces evaluation at the same point on U. On arbitrary
functions, the operator preserves the value of any constant fibre. -/
private theorem Rich.fibre_operator (h : Rich σ U) (hu : (1 : X → F) ∈ U) :
    ∃ A : (X → F) →ₗ[F] (X → F), (∀ g ∈ U, A g ∈ plain X F) ∧
      ∀ g x b, (∀ y, σ y = σ x → g y = b) → A g x = b := by
  choose T hT a ha using h.interpolate
  let x₀ := Classical.arbitrary X
  let A : (X → F) →ₗ[F] (X → F) := {
    toFun g x := ∑ y ∈ T (σ x), a (σ x) x₀ y * g y
    map_add' g k := by ext x; simp [mul_add, Finset.sum_add_distrib]
    map_smul' b g := by ext x; simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨A, fun g hg x y => ?_, fun g x b hg => ?_⟩
  · exact (ha (σ x) _ hg x₀).symm.trans (ha (σ y) _ hg x₀)
  · have h₁ := ha (σ x) _ (U.smul_mem b hu) x₀
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h₁
    change (∑ y ∈ T (σ x), a (σ x) x₀ y * g y) = b
    exact (Finset.sum_congr rfl fun y hy => congrArg _ (hg y (hT (σ x) y hy))).trans h₁.symm

/-- Apply the fibre operator at the positions in J, then restrict along a
section of σ. Outside J we only need to preserve constant sections. -/
private theorem Rich.colour_retraction (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (J : Finset ι) :
    ∃ P : Arr ι X F →ₗ[F] Arr ι C F, (∀ f, P (colourPull σ f) = f) ∧
      (∀ (R : Finset C) (S : Finset ι), ∀ g ∈ vanish F ((board σ R).K S),
        P g ∈ vanish F ((board id R).K S)) ∧
      ∀ j, ∀ g ∈ low (if j ∈ J then U else plain X F) j, P g ∈ low (plain C F) j := by
  obtain ⟨A,hA,hfix⟩ := h.fibre_operator hu
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨τ,hτ⟩ := (h.surjective hu).hasRightInverse
    have hs (x : ι → C) : σ ∘ τ ∘ x = x := funext fun j => hτ (x j)
    refine ⟨colourPull τ, fun f => funext fun x => congrArg f (hs x), ?_, ?_⟩
    · intro R S g hg x hx
      apply hg
      change (board id R).K S (σ ∘ τ ∘ x)
      rwa [hs]
    · intro j g hg
      simp only [Finset.notMem_empty, ite_false] at hg
      exact colourPull_low τ (plain_one C F) hg
  | @insert k J hk ih =>
    obtain ⟨P,hP,hv,hl⟩ := ih
    have he (x : ι → X) (y : X) (hy : σ y = σ (x k)) :
        σ ∘ update x k y = σ ∘ x := by
      rw [comp_update, hy]
      exact update_eq_self k (σ ∘ x)
    refine ⟨P.comp (along k A), ?_, ?_, ?_⟩
    · intro f
      refine (congrArg P ?_).trans (hP f)
      funext x
      rw [along_apply]
      exact hfix _ _ _ fun y hy => congrArg f (he x y hy)
    · intro R S g hg
      apply hv R S
      intro x hx
      rw [along_apply]
      apply hfix
      intro y hy
      apply hg
      change (board id R).K S (σ ∘ update x k y)
      rw [he x y hy]
      exact hx
    · intro j g hg
      apply hl
      by_cases e : j = k
      · subst j
        rw [ite_eq_right hk]
        rw [ite_eq_left (Finset.mem_insert_self k J)] at hg
        intro x
        rw [along_slice]
        exact hA _ (hg x)
      · simp only [Finset.mem_insert, e, false_or] at hg
        exact along_low _ (Ne.symm e) hg

/-- Detection for a rich code containing 1 implies detection for constant
functions on the colour board, with the same positions and allowed colours. -/
theorem Rich.plain_detects (h : Rich σ U) (hu : (1 : X → F) ∈ U)
    (hd : Detects U (board σ R) S i J) :
    Detects (plain C F) (board id R) S i J := by
  intro f hf
  have hp : colourPull σ f ∈ mix U (board σ R) S J :=
    map_mix (colourPull σ) (fun _ hg x hx => hg (σ ∘ x) hx)
      (fun _ _ _ hg => colourPull_low σ hu hg) hf.2
  have hm : colourPull σ f ∈ mix U (board σ R) (S.erase i) J :=
    hd ⟨colourPull_low σ hu hf.1, hp⟩
  obtain ⟨P,hP,hv,hl⟩ := h.colour_retraction hu J
  change f ∈ mix (plain C F) (board id R) (S.erase i) J
  rw [← hP f]
  exact map_mix P (hv R (S.erase i)) (fun j hj g hg => hl j g (by rwa [ite_eq_left hj])) hm

/-- On a finite set of positions, one retraction works simultaneously for
every allowed set of colours, every position set and every low space. -/
theorem Rich.all_retraction [Fintype ι] (h : Rich σ U) (hu : (1 : X → F) ∈ U) :
    ∃ P : Arr ι X F →ₗ[F] Arr ι C F,
      (∀ f : Arr ι C F, P (fun x => f (σ ∘ x)) = f) ∧
      (∀ (R : Finset C) (S : Finset ι) (g : Arr ι X F),
        g ∈ vanish F ((board σ R).K S) → P g ∈ vanish F ((board id R).K S)) ∧
      (∀ j (g : Arr ι X F), g ∈ low U j → P g ∈ low (plain C F) j) := by
  obtain ⟨P,hP,hv,hl⟩ := h.colour_retraction (ι := ι) hu Finset.univ
  exact ⟨P,hP,hv,fun j g hg => hl j g (by rwa [ite_eq_left (Finset.mem_univ j)])⟩

end Ramsey.Palette

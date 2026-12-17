module
public import Ramsey.WitnessMap

@[expose] public section

/-! # Semantic lower bounds for the binary clique formula

The prefix restriction already fixes the selector to true. We transport
its obstruction to the cube of label bits, keeping the proofs themselves
on their original domain. In particular each refutation still ends at the
full cube, and the same prefix restriction computes both relative ranks.
-/

noncomputable section
open scoped Classical
namespace Ramsey.Parity

set_option synthInstance.maxSize 1024

/-- A line falsifying a single forbidden pair of labels. The two positions
are distinct, and the labels may coincide since loops are absent. -/
def cliqueLeaf {m : ℕ} (g : RG m) (L : Set (Point (Positions m × Fin m))) : Prop :=
  ∃ i j : Positions m, i ≠ j ∧ ∃ x y : Vert m, edge g x y = false ∧
    ∀ a ∈ L, (fun b => a (i,b)) = x ∧ (fun b => a (j,b)) = y

section Selector

variable {σ τ : Type} {k D : ℕ}

private def precompPoint (u : Point σ → Point τ) : Func τ →ₗ[K] Func σ where
  toFun f a := f (u a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem precomp_V (u : Point σ → Point τ)
    (hu : ∀ z, precompPoint u (coord z) ∈ V σ 1) {f : Func τ} (hf : f ∈ V τ k) :
    precompPoint u f ∈ V σ k := by
  suffices V τ k ≤ (V σ k).comap (precompPoint u) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  apply (V_mono σ hs)
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    have he : precompPoint u (bitMon K (∅ : Finset τ)) = 1 := by
      funext a
      simp [precompPoint,bitMon]
    rw [he]
    exact one_V _ _
  | @insert z s hz ih =>
    have he : precompPoint u (bitMon K (insert z s)) =
        precompPoint u (bitMon K s) * precompPoint u (coord z) := by
      funext a
      simp [precompPoint,bitMon,Finset.prod_insert hz,coord,mul_comm]
    rw [he,Finset.card_insert_of_notMem hz]
    exact mul_V ih (hu z)

private def forgetSelector (a : Point (Option σ)) : Point σ := fun z => a (some z)

private def setSelector (a : Point σ) : Point (Option σ) := fun z => z.elim true a

private theorem forget_V {f : Func σ} (hf : f ∈ V σ k) :
    precompPoint forgetSelector f ∈ V (Option σ) k :=
  precomp_V _ (fun z => coord_V (some z)) hf

private theorem set_V {f : Func (Option σ)} (hf : f ∈ V (Option σ) k) :
    precompPoint setSelector f ∈ V σ k := by
  refine precomp_V _ ?_ hf
  rintro (_|z)
  · exact one_V _ _
  · exact coord_V z

private theorem set_approx {L : Set (Point σ)} {f : Func (Option σ)}
    (h : Approx (forms (setSelector '' L)) k f) :
    Approx (forms L) k (precompPoint setSelector f) := by
  induction h with
  | one => exact Approx.one
  | @more j P g _ hg ih =>
    exact ih.more (g := precompPoint setSelector g)
      ⟨set_V hg.1,fun a ha => hg.2 _ ⟨a,ha,rfl⟩⟩

variable {I : Space (Option σ)} {E : τ → Point (Option σ)}

private theorem forget_stable (h : Stable I D) :
    Stable (I.comap (precompPoint forgetSelector)) D := by
  intro j hj f hf hi z
  exact h j hj _ (forget_V hf) hi (some z)

/-- Restoring the selector changes no value on the restricted cube. -/
private theorem set_mem_iff (hE : ∀ x, E x none = true) (hI : zeroOn E ≤ I)
    (f : Func (Option σ)) :
    precompPoint setSelector f ∈ I.comap (precompPoint forgetSelector) ↔ f ∈ I := by
  have he (x : τ) : setSelector (forgetSelector (E x)) = E x := by
    funext z
    cases z
    · exact (hE x).symm
    · rfl
  rw [Submodule.mem_comap]
  constructor
  · intro h
    exact in_of_agree hI h (fun x => congrArg f (he x).symm)
  · intro h
    exact in_of_agree hI h (fun x => congrArg f (he x))

/-- Restricting functions to the selector-true face maps each degree
space onto the corresponding degree space of the smaller cube. Taking the
quotient by any obstruction supported on that face preserves the rank. -/
private theorem forget_qr [Fintype σ] (hE : ∀ x, E x none = true)
    (hI : zeroOn E ≤ I) (j : ℕ) :
    qr (V σ j) (I.comap (precompPoint forgetSelector)) = qr (V (Option σ) j) I := by
  let B := I.comap (precompPoint forgetSelector)
  have hd : (V (Option σ) j).map (precompPoint setSelector) = V σ j := by
    apply le_antisymm
    · exact Submodule.map_le_iff_le_comap.mpr fun _ hf => set_V hf
    · exact fun f hf => ⟨_,forget_V hf,rfl⟩
  have hB : B.comap (precompPoint setSelector) = I :=
    Submodule.ext fun f => set_mem_iff hE hI f
  change qr (V σ j) B = _
  rw [← hd, qr_eq_finrank_map_mkQ, ← Submodule.map_comp _ B.mkQ, ← qr_ker,
    LinearMap.ker_comp, Submodule.ker_mkQ, hB]

end Selector

variable {m a b t : ℕ} {z : ℝ} {e : Fin a ⊕ Fin b ≃ Fin m} {g : RG m}

private theorem clique_admissible {I : Space (Var (Positions m) (Fin m))}
    {τ : Type} {E : τ → Point (Var (Positions m) (Fin m))} {w : ℕ}
    (hE : ∀ x, E x none = true) (hI : zeroOn E ≤ I)
    (h : Admissible (leaf (Positions m) g) I w) :
    Admissible (cliqueLeaf g) (I.comap (precompPoint forgetSelector)) w := by
  rintro L ⟨i,j,hij,x,y,hxy,hL⟩
  have hl : leaf (Positions m) g (setSelector '' L) := by
    refine ⟨i,j,hij,x,y,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    rw [booleanEval_ramseyInput,ite_eq_left]
    exact ⟨(hL u hu).1,(hL u hu).2,Or.inr (by simp [setSelector,hxy])⟩
  obtain ⟨k,hk,Q,hQ,hq⟩ := h _ hl
  exact ⟨k,hk,_,(set_mem_iff hE hI Q).mpr hQ,set_approx hq⟩

private theorem zeroOn_obstruction {ι α β γ : Type} [DecidableEq ι]
    (e : γ ⊕ β ≃ α) (p : ι → γ → Bool) {G : Family ι (β → Bool)} {d r : ℕ} :
    zeroOn (extendPoint e p) ≤ obstruction e p G d r := by
  intro f hf
  have h : pull e p f = 0 := funext hf
  rw [obstruction, Submodule.mem_comap, h]
  exact Submodule.zero_mem _

/-- Uniform semantic depth-four bounds for the clique formula, counting
the shared list of top products. -/
def CliqueWideBounds (m b : ℕ) (g : RG m) : Prop :=
  ∀ w t : ℕ, ∀ z : ℝ, 1 ≤ w → 2*m+1 ≤ 2*(t*w) → 6*(t*w) < threshold b →
    2^64*(t*w) ≤ 3*m*b → 0 < z → z ≤ 1/4 →
    8*z*(3*(m:ℝ)^2 + 1) ≤ ↑(t*w) →
    ∀ s n, DepthFour (cliqueLeaf g) w s n → Real.exp (z^w*t/2) ≤ 4*(s:ℝ)

end Ramsey.Parity

namespace Ramsey
open Parity

set_option synthInstance.maxSize 1024
variable {a b m t : ℕ} {z : ℝ} {e : Fin a ⊕ Fin b ≃ Fin m} {g : RG m}

/-- The underlying clique formula has the same affine DAG lower bound. -/
theorem Witnesses.clique_affine (h : Witnesses e g) (hb : 512 ≤ b)
    (hw : 2*m+1 ≤ t) (hd : 3*t+2 < threshold b)
    (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(Fintype.card (Var (Positions m) (Fin m)) : ℝ) ≤ t)
    (n : ℕ) (π : Refutation (cliqueLeaf g) n) :
    Real.exp (z*t/2) ≤ 2*(n:ℝ) := by
  obtain ⟨p,hp,hg⟩ := h K
  have hr : 3 ≤ b/8 := by omega
  have stab := forget_stable (obstruction_stable e p hr hd hg)
  have had := obstruction_admissible e p hp g hr (b/32)
  rw [Fintype.card_fin] at had
  have hi := clique_admissible (fun _ => rfl) (zeroOn_obstruction e p) had
  apply affine_size π stab _ hi hw le_rfl hz hz'
  · refine le_trans ?_ ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp [Var,Fintype.card_option]
  · exact fun h1 => obstruction_proper e p hg h1

/-- A passing test over the binary field suffices for semantic depth four. -/
theorem Witnesses.clique_wide (h : Witnesses e g) (hb : 512 ≤ b) (hk : 3*m ≤ b^2) :
    CliqueWideBounds m b g := by
  intro w t z hw hw' hd hj hz hz' ht s n π
  obtain ⟨p,hp,hg⟩ := h K
  have hr : 3 ≤ b/8 := by omega
  have stab := forget_stable (obstruction_stable e p hr hd hg)
  have had := obstruction_admissible e p hp g hr (b/32)
  rw [Fintype.card_fin] at had
  have hi := clique_admissible (fun _ => rfl) (zeroOn_obstruction e p) had
  let E := extendPoint e p
  have hE : ∀ x, E x none = true := fun _ => rfl
  apply depth_four_size (e:=forgetSelector ∘ E) π stab _ hi hw' le_rfl hw hz hz'
  · refine le_trans ?_ ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp [Positions,sq,mul_assoc]
  · intro j h
    have aux := half_rank (j:=j) (r:=b/8) (G:=sampled (alwaysOn (Positions m))
      (restrictRows (embedLabel e p) g)) e p (by simpa using hb)
      (by simpa [Positions] using hk)
      (by simpa [Positions] using ((Nat.mul_le_mul_left (2^64) h).trans hj))
    rw [Fintype.card_fin] at aux
    have he : zeroOn (forgetSelector ∘ E) =
        (zeroOn E).comap (precompPoint forgetSelector) := by
      exact Submodule.ext fun _ => Iff.rfl
    rw [he,forget_qr hE le_rfl,forget_qr hE (zeroOn_obstruction e p)]
    exact aux hg
  · exact fun _ hf => zeroOn_obstruction e p hf

end Ramsey

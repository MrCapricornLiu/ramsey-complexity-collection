module
public import Ramsey.Excess.Route
public import Ramsey.Excess.Goal
public import Ramsey.Slice.Embed

/-! # Quadratic price on any uniformly labelled copy -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open BinaryRamsey Ramsey.Signed
open Ramsey.Slice (Coeff Legal total)
open Ramsey.Parity (K Func)
namespace Ramsey.Excess

variable {m r n u s a : ℕ} {Z U : Type} [Fintype Z] {G : SimpleGraph (Vertex r n)} {g : RG m}

lemma price (hr : 4 ≤ r) (hm : m ≤ 2^25*r)
    (ht : 2*r + Fintype.card Z = 3*m) (hG : Hard G)
    (D : Display G (simple g) Z) (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (hp : s ∈ Critical.Counts (Core.inputs (Core.signed g)) a) :
    m^2 < 2^56 * (s-u) := by
  obtain ⟨_,⟨B,T,hB,hT,rfl⟩,hs⟩ := Critical.lower hp
  have hv := Critical.rank_lower hu hB hT
  have hl := required hG D ht (T:=T)
    ⟨fun f hf => Submodule.span_mono hB (hT.1 f hf),hT.2⟩
  have h₁ : 16 ≤ r*r := by nlinarith
  have h₂ : r*r < 64*(s-u) := by omega
  have h₃ := Nat.pow_le_pow_left hm 2
  rw [mul_pow,sq r] at h₃
  omega

lemma on_copy (hr : 4 ≤ r) (hm : m ≤ 2^25*r) (ht : 2*r + Fintype.card Z = 3*m)
    (hG : Hard G) (P : SimpleGraph U) (hP : ∀ S b, Slice.Hom P.Adj S b → S.card < 3*m)
    (D : Display G P Z) (e : Vert m ≃ U) : Quadratic (P.comap e) := by
  obtain ⟨p,hp⟩ := representative (P.comap e)
  have h := Slice.absent hP e hp
  have hu : Unsat (simple p) := unsat_of_not_bad (Equiv.refl _) p h
  obtain ⟨u,_,hmin,_⟩ := Core.least_exists p hu
  obtain ⟨hc,hd⟩ := (Parity.no_homogeneous_iff p (3*m)).mpr h
  rw [hp] at hu hmin hc hd
  refine ⟨hu,hc,hd,u,hmin,fun g hg => ?_⟩
  rw [← hg] at hu hmin
  obtain ⟨v,hv,hv',_⟩ := Core.least_exists g hu
  obtain rfl : u = v := hmin.unique hv'
  let D' : Display G (simple g) Z := D.comp e.symm (by
    intro x y hxy
    rw [hg]
    simpa using hxy)
  refine ⟨fun _ _ h' => price hr hm ht hG D' hv h',fun a hw => ?_⟩
  refine ⟨?_,(Core.ramsey_products (by omega : 1 ≤ a) (by omega) hv).1⟩
  have hs := Critical.short _ _ _ _ _ hv (fun i => (Critical.full_width g i).trans hw)
  simpa [Variable,Position] using hs

lemma pad [Fintype U] (hr : 4 ≤ r) (hm : m ≤ 2^25*r) (ht : 2*r + Fintype.card Z = 3*m)
    (hG : Hard G) (P : SimpleGraph U)
    (hc : ∀ S, Slice.Hom P.Adj S true → S.card < 3*m)
    (hi : ∀ S, Slice.Hom P.Adj S false → S.card ≤ m-2)
    (hs : Fintype.card U ≤ 2^m) (D : Display G P Z) :
    ∃ Q : SimpleGraph (Vert m), ∀ e : Equiv.Perm (Vert m), Quadratic (reindex e Q) := by
  let V := Fin (2^m - Fintype.card U)
  obtain ⟨Q,hp⟩ := Slice.padding V (by omega : 1 ≤ m) (by simp [V])
  let H := Slice.together P.Adj Q (fun _ _ h => h.symm) P.loopless.irrefl
  have hh : ∀ S b, Slice.Hom H.Adj S b → S.card < 3*m :=
    Slice.detach hc hi hp (by omega)
  have he : Fintype.card (Vert m) = Fintype.card (U ⊕ V) := by
    unfold V Vert
    rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le hs,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool]
  let e := Fintype.equivOfCardEq he
  exact ⟨H.comap e, fun u => on_copy hr hm ht hG H hh
    (D.comp Sum.inl (fun _ _ h => h)) (u.trans e)⟩

end Ramsey.Excess

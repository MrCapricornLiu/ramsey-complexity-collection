module
public import Ramsey.Near.Relative
public import Ramsey.Near.Result

/-! # Attainment in all five cost models -/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey
namespace Ramsey.Near
open Parity (K)
open StrictResPC (clause indicator indicator_one falsifies_clause)

variable {m u d n v : ℕ} {g : RG m}

theorem strict_lower (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (h : Nonempty (StrictResPC (StrictResPC.clause K ∘ Core.signed g) d n)) :
    2*u-1 ≤ n := by
  obtain ⟨π⟩ := h
  obtain ⟨V,hV,hsize⟩ := π.small_cover (P:=indicator K ∘ Core.signed g) (fun i x =>
    (falsifies_clause K _ _).trans (indicator_one K _ _).symm)
  have hv : V.card ∈ Core.coreSizes (Core.signed g) := by
    refine ⟨V,rfl,?_⟩
    push Not
    intro x
    obtain ⟨i,hi,hx⟩ := hV x
    exact ⟨i,hi,(falsifies_clause K _ _).mp hx⟩
  have := hu.2 hv
  omega

theorem eq_lower (hu : IsLeast (Core.coreSizes (Core.signed g)) u) (hd : 1 ≤ d)
    (h : Nonempty (ResPC (ramseyInputs (Positions m) K g) d n)) : 2*u-1 ≤ n := by
  apply strict_lower (d:=d) hu
  rwa [StrictResPC.cnf_iff K hd,Core.range_eq]

theorem optima (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hl : m^2*(2^m)^2 < 2^32*u) (hv : u ≤ v)
    (hc : 4*(2*m+1)*v ≤ 4*(2*m+1)*u + (3*m).choose 2 * (2^m)^2)
    (h : Costs g d v) : Optima g u d := by
  obtain ⟨he,hM⟩ := overhead hm hl hv hc
  obtain ⟨⟨n,hn,tr,eq,sq,π,hπ⟩,t,ht,hs⟩ := h
  have hnode := node_error (by omega : 0 < u) he hn
  have hw := (Core.ramsey_products (w:=2*m) (by omega) le_rfl hu).2
  refine ⟨attained (fun _ ht => eq_lower hu hd ht.respc) tr hnode,
    attained (fun _ => eq_lower hu hd) eq hnode,
    attained (fun _ => strict_lower hu) sq hnode,
    attained (t:=π.used.card) ?_ ⟨n,π,rfl⟩ ?_,
    attained ?_ ht ?_,fun _ _ hh => Critical.improved hu hh⟩
  · rintro _ ⟨_,p,rfl⟩
    exact (hw _ _ p).2
  · rw [Nat.add_mul]
    have := Nat.mul_le_mul_left m hπ
    omega
  · intro _ hh
    have := Critical.improved hu hh
    omega
  rw [Nat.add_mul]
  have hs' := Nat.mul_le_mul_left m hs
  rw [Nat.mul_add] at hs'
  omega

theorem joint {G : SimpleGraph (Vert m)} (hm : 1 ≤ m) (h : Result m G) :
    Joint m G := by
  refine ⟨h,?_⟩
  obtain ⟨hh,u,hu,hl,he⟩ := h
  refine ⟨u,hu,?_⟩
  intro g hg
  obtain ⟨v,hv,hc,h⟩ := he g hg
  obtain ⟨w,hw,hw',_⟩ := Core.least_exists g (hg.symm ▸ hh.1.1)
  rw [hg] at hw'
  obtain rfl := hu.unique hw'
  exact optima hw hm (by omega) hl hv hc h

end Ramsey.Near

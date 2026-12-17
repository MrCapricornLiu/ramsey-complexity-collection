module
public import Ramsey.Near.Tail
public import Ramsey.Near.Optima

/-! # From a single repair to simultaneous attained optima -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Near.Tradeoff

variable {m t : ℕ}

open BinaryRamsey
variable {u v n : ℕ}

theorem attained {S : Set ℕ} {x y : ℕ}
    (h : ∀ n ∈ S, x ≤ n) (hn : n ∈ S) (hv : n ≤ y)
    (he : (y:ℝ) ≤ (1+error m t)*x) : Between m t x y S := by
  have hl : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem (show S.Nonempty from ⟨_,hn⟩),fun _ ha => Nat.sInf_le ha⟩
  have hu := (hl.2 hn).trans hv
  exact ⟨_,hl,h _ hl.1,hu,(Nat.cast_le.mpr hu).trans he⟩

theorem relative (hm : 1 ≤ m) (hl : m^2*(2^m)^2 < 2^32*u)
    (hv : u ≤ v) (hc : (v:ℝ) ≤ u + 4 * ((3*m).choose 2 : ℝ) * ((2:ℝ)^m)^2 * eta m t) :
    ((2*v-1:ℕ):ℝ) ≤ (1+error m t)*((2*u-1:ℕ):ℝ) ∧
    (v:ℝ) ≤ (1+error m t)*u ∧
    ((v+(3*m*m+1)/2:ℕ):ℝ) ≤ (1+error m t)*u := by
  have hu : 1 ≤ u := by omega
  have hl' : (m:ℝ)^2*((2:ℝ)^m)^2 ≤ 2^32*(u:ℝ) := by exact_mod_cast hl.le
  have hpair : (↑((3*m).choose 2):ℝ) ≤ 9*(m:ℝ)^2 := by
    have hx : (3*m).choose 2 ≤ (3*m)^2 := Nat.choose_le_pow _ _
    push_cast at *
    exact le_trans (Nat.cast_le.mpr hx) (by push_cast; ring_nf; exact le_rfl)
  have h₁ : (v:ℝ) ≤ u + 36*2^32*u*eta m t := by
    have hn : 0 ≤ eta m t := by unfold eta; positivity
    refine hc.trans ?_
    have h₂ := mul_le_mul_of_nonneg_right hpair (show 0 ≤ ((2:ℝ)^m)^2 by positivity)
    have h₃ : 4 * ((3*m).choose 2 : ℝ) * ((2:ℝ)^m)^2 ≤ 36*2^32*u := by
      linarith only [h₂,hl']
    exact add_le_add_right (mul_le_mul_of_nonneg_right h₃ hn) _
  have h₂ : (((3*m*m+1)/2:ℕ):ℝ) ≤ 2*2^32*u*(1/((2:ℝ)^m)^2) := by
    have hM : (3*m*m+1)/2 ≤ 2*m^2 := by
      have : 3*m*m = 3*m^2 := by ring
      have : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
      omega
    calc
      _ ≤ 2*(m:ℝ)^2 := by exact_mod_cast hM
      _ ≤ _ := by rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]; linarith only [hl']
  have hn : 0 ≤ (u:ℝ)*eta m t := by unfold eta; positivity
  have hx : 0 ≤ (u:ℝ)*(1/((2:ℝ)^m)^2) := by positivity
  have h₃ : ((v+(3*m*m+1)/2:ℕ):ℝ) ≤ (1+error m t)*u := by
    rw [Nat.cast_add]
    unfold error
    linarith only [h₁,h₂,hn,hx]
  refine ⟨?_,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans h₃,h₃⟩
  have hn' : 0 ≤ error m t := by unfold error eta; positivity
  have hi : (u:ℝ) ≤ ((2*u-1:ℕ):ℝ) := by exact_mod_cast (show u ≤ 2*u-1 by omega)
  have h₄ : 2*((v:ℝ)-u) ≤ error m t * u := by
    unfold error
    linarith only [h₁,hn,hx]
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left hi hn')
  rw [Nat.cast_sub (by omega : 1 ≤ 2*v),Nat.cast_sub (by omega : 1 ≤ 2*u)] at *
  push_cast at h₅ ⊢
  linarith only [h₅]

theorem all_costs {g : RG m} {h : ℕ}
    (hu : IsLeast (Core.coreSizes (Core.signed g)) u)
    (hl : m^2*(2^m)^2 < 2^32*u) (hs : Local.NoLocal g (m-h))
    (hp : 1 ≤ t) (hh : h ≤ t) (ht : t < m) : At g u t := by
  obtain ⟨v,hv,hc,hcost⟩ := repair hu.1 hs hp hh ht
  obtain ⟨he,hp',hs'⟩ := relative (by omega : 1 ≤ m) hl hv hc
  refine ⟨v,hv,hc,hcost,?_⟩
  obtain ⟨⟨n,hn,tr,eq,sq,π,hπ⟩,s,hs,hss⟩ := hcost
  have hw := (Core.ramsey_products (w:=2*m) (by omega) le_rfl hu).2
  have hd : 1 ≤ m+t := by omega
  have hn' : n ≤ 2*v-1 := by omega
  refine ⟨attained (fun _ ht => eq_lower hu hd ht.respc) tr hn' he,
    attained (fun _ => eq_lower hu hd) eq hn' he,
    attained (fun _ => strict_lower hu) sq hn' he,
    attained (n:=π.used.card) ?_ ⟨n,π,rfl⟩ hπ hp',
    attained ?_ hs hss hs', fun _ _ hh => Critical.improved hu hh⟩
  · rintro _ ⟨_,p,rfl⟩
    exact (hw _ _ p).2
  intro _ hh
  have := Critical.improved hu hh
  omega

end Ramsey.Near.Tradeoff

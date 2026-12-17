module
public import Ramsey.Palette.MaximumNumbers
public import Ramsey.Palette.Semantic

@[expose] public section

/-! # Maximum of minimum costs, uniformly over the support budget -/

noncomputable section
open BinaryRamsey Filter
open scoped Classical
namespace Ramsey.Palette.Maximum

set_option synthInstance.maxSize 1024
variable {m L q a : ℕ}

theorem representable (m : ℕ) : ∃ ρ : Names m → RG m, Represents ρ := by
  have h (u : Names m) := representative (instanceGraph u)
  choose ρ hρ using h
  exact ⟨ρ,hρ⟩

theorem support_eq (d : ℕ) : 2*(2^d)^2 = 2^(2*d+1) := by
  rw [pow_succ 2 (2*d),mul_comm 2 d,pow_mul,mul_comm]

theorem of_joint (ha : 1 ≤ a) (hq : 2 ≤ q) (hm : 2^23 ≤ m)
    (ha' : 4*cost 2*a ≤ m) (hq' : 4*cost q*((q-1)*a) ≤ m)
    (hc : 3 ≤ factor a q * (m:ℝ)) (hl : 2*(2^partBits m)^2 ≤ L) (hl' : L ≤ 2^m) :
    Profile a q m L (factor a q) := by
  rw [support_eq] at hl
  let s := Nat.log 2 L
  let p := witness m (partBits m) s
  have h := Range.of_limit hm hl hl'
  have hs : 1 ≤ s := (by omega : 1 ≤ 2*partBits m + 1).trans h.move
  obtain ⟨up,hinv,hp,low,extra⟩ := Palette.joint hm hl hl'
  have small (k) (hk : k ≤ 2^(32*m*(s+1))) := node_window (L:=L) rfl hs hk
  have big (k) (π : Branch.Refutation (instanceGraph p) k) :=
    parity (L:=L) rfl hs ha hq hc (low.1 k π)
  refine ⟨hinv,hp,fun u => (Branch.noClique_iff_unsat _).mp
      (multipart_noClique h.fit.1 h.fit.2.1 u),
    worst hp ?_ ?_, worst hp ?_ ?_, representable m, ?_⟩
  · rintro k ⟨height,t⟩
    exact big k t.refutation.choose
  · intro u hu
    obtain ⟨k,hk,ht,_⟩ := (up u hu).1.2.1
    exact ⟨k,⟨_,ht⟩,small k hk⟩
  · exact fun k π => big k (Classical.choice π)
  · intro u hu
    obtain ⟨k,hk,_,π,_⟩ := (up u hu).1.2.1
    exact ⟨k,⟨π⟩,small k hk⟩
  intro ρ hρ
  have hρp := hρ p
  have ls := low.2 (ρ p) hρp
  have es := extra (ρ p) hρp
  refine ⟨worst hp ?_ ?_,fun F _ => worst hp ?_ ?_,worst hp ?_ ?_,?_⟩
  · intro k π
    exact parity (L:=L) rfl hs ha hq hc (ls.2 k (Classical.choice π))
  · intro u hu
    obtain ⟨k,hk,_,π,_⟩ := (up u hu).1.2.1
    change Branch.Refutation (instanceGraph u) k at π
    rw [← hρ u] at π
    exact ⟨k,⟨Branch.affineProof (ρ u) π⟩,small k hk⟩
  · intro d D
    have hd : (m:ℝ)*s ≤ 4096*(d:ℝ) := by exact_mod_cast ls.1 F d D
    exact (degree_window (m:=m) (L:=L) rfl hs).1.trans (by linarith)
  · intro u hu
    exact ⟨_,(up u hu).1.2.2 (ρ u) (hρ u) F,(degree_window (m:=m) (L:=L) rfl hs).2⟩
  · rintro t ⟨k,π,rfl⟩
    exact semantic (L:=L) rfl hs (positive ha hq) hc
      ((min_le_right _ _).trans (min_le_left _ _)) (es.1 a ha ha' k π)
  · intro u hu
    obtain ⟨k,hk,hprod,_⟩ := (up u hu).2 (ρ u) (hρ u)
    obtain ⟨π,hπ⟩ := hprod a ha
    exact ⟨π.used.card,⟨k,π,rfl⟩,small _ (hπ.trans hk)⟩
  intro F _ _ he
  subst q
  refine worst hp ?_ ?_
  · intro k π
    exact semantic (L:=L) rfl hs (positive ha hq) hc
      ((min_le_right _ _).trans (min_le_right _ _)) (es.2 F a ha hq' k (Classical.choice π))
  · intro u hu
    obtain ⟨k,hk,_,heq⟩ := (up u hu).2 (ρ u) (hρ u)
    exact ⟨k,heq F a ha,small k hk⟩

theorem tradeoff : Goal := by
  intro a q ha hq
  refine ⟨factor a q,positive ha hq,?_⟩
  filter_upwards [eventually_ge_atTop (2^23 : ℕ),eventually_ge_atTop (4*cost 2*a),
      eventually_ge_atTop (4*cost q*((q-1)*a)), Minimum.eventually_large (positive ha hq)]
    with m hm ha' hq' hc
  exact fun _ => of_joint ha hq hm ha' hq' hc

end Ramsey.Palette.Maximum

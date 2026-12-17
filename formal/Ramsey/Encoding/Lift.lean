module
public import Ramsey.Encoding.LiftInput

@[expose] public section

/-! # Transferring the four lower bounds to position-dependent encodings

A falsifying set that forces even one wrong prefix bit has a one-factor
certificate vanishing on the restriction. For every other leaf the
global permutation gives the same original input polynomial.
-/

noncomputable section
open scoped Classical
open Function BinaryRamsey
namespace Ramsey.Encoding

open Parity (K V Func Approx forms coord coord_V one_V zeroOn extendPoint obstruction pull)

variable {a b m n s d r t w : ℕ} {z : ℝ}
  {e : Fin a ⊕ Fin b ≃ Fin m} {p : Positions m → Vert a}
  {g : RG m} {L : Names m} {v : Equiv.Perm (Vert m)}

/-- One bit of a rejected name separates the entire falsifying set U
from the restricted cube. -/
theorem mismatch_factor {U : Set (Assignment m)} {i : Positions m} {x : Vert m}
    (hm : pref e x ≠ p i) (hx : ∀ u ∈ U, (fun k => u (some (i,k))) = x) :
    ∃ Q ∈ zeroOn (extendPoint e p), Approx (forms U) 1 Q := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hm
  let bit : Variable m := some (i,e (.inl k))
  let Q : Func (Variable m) := if p i k then 1 - coord bit else coord bit
  have hd : Q ∈ V (Variable m) 1 := by
    unfold Q
    split
    · exact Submodule.sub_mem _ (one_V _ _) (coord_V bit)
    · exact coord_V bit
  have off (u : Assignment m) : Q u = 0 ↔ u bit = p i k := by
    cases h : p i k <;> cases h' : u bit <;> simp [Q,h,coord,h']
  have onU (u : Assignment m) (hu : u ∈ U) : Q u = 1 := by
    apply (show ∀ c : K, c ≠ 0 → c = 1 by decide)
    intro h
    have hbit : u bit = pref e x k := congrFun (hx u hu) _
    exact hk (hbit.symm.trans ((off _).mp h))
  refine ⟨Q,?_,?_⟩
  · intro y
    apply (off _).mpr
    simp [bit,extendPoint,embedLabel]
  · have hform : Q-1 ∈ forms U := by
      refine ⟨Submodule.sub_mem _ hd (one_V _ _),fun u hu => ?_⟩
      simp [onU u hu]
    simpa using (Approx.one (A:=forms U)).more hform

private theorem zeroOn_le {G : Family (Positions m) (Vert b)} :
    zeroOn (extendPoint e p) ≤ obstruction e p G d r := by
  intro f hf
  have h : pull e p f = 0 := funext hf
  rw [obstruction,Submodule.mem_comap,h]
  exact Submodule.zero_mem _

/-- Every weak leaf has a short product certificate in the obstruction
chosen by the passing restriction. -/
theorem Compatible.obstruction_admissible (hc : Compatible L v e p) (hp : Injective p)
    (g : RG m) (hr : 3 ≤ r) (d : ℕ) :
    Parity.Admissible (leaf g L) (obstruction e p
      (sampled (alwaysOn (Positions m))
        (restrictRows (embedLabel e p) (fun u w => g (v u) (v w)))) d r) (2*m+1) := by
  rintro U ⟨i,j,hij,x,y,hU⟩
  have labels (u) (hu : u ∈ U) :
      (fun k => u (some (i,k))) = x ∧ (fun k => u (some (j,k))) = y := by
    have h := hU u hu
    rw [booleanEval_input] at h
    split at h
    · rename_i h'
      exact ⟨h'.1,h'.2.1⟩
    · exact (zero_ne_one h).elim
  by_cases hx : pref e x = p i
  · by_cases hy : pref e y = p j
    · have had := Parity.obstruction_admissible e p hp (fun u w => g (v u) (v w)) hr d
      rw [Fintype.card_fin] at had
      refine had U ⟨i,j,hij,x,y,?_⟩
      rwa [hc.input_eq g hx hy] at hU
    · obtain ⟨Q,hQ,h⟩ := mismatch_factor hy (fun u hu => (labels u hu).2)
      exact ⟨1,by omega,Q,zeroOn_le hQ,h⟩
  · obtain ⟨Q,hQ,h⟩ := mismatch_factor hx (fun u hu => (labels u hu).1)
    exact ⟨1,by omega,Q,zeroOn_le hQ,h⟩

/-- The passing witness can depend on the field. -/
theorem Pass.pc (h : Pass L e g) (hb : 512 ≤ b) (F : Type) [Field F]
    (d : ℕ) (hd : d < threshold b) : ¬PC (inputs F g L) d 1 := by
  intro π
  obtain ⟨v,p,hp,hc,hg⟩ := h F
  exact no_pc_of_regular (by omega : 3 ≤ b/8) hd hg (hc.restrict_pc hp g π)

theorem Pass.affine (h : Pass L e g) (hb : 512 ≤ b) (hw : 2*m+1 ≤ t)
    (hd : 3*t+2 < threshold b) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(3*(m:ℝ)^2+1) ≤ t) (π : Parity.Refutation (leaf g L) n) :
    Real.exp (z*t/2) ≤ 2*(n:ℝ) := by
  obtain ⟨v,p,hp,hc,hg⟩ := h K
  have hr : 3 ≤ b/8 := by omega
  have stab := Parity.obstruction_stable e p hr hd hg
  have had := hc.obstruction_admissible hp g hr (b/32)
  apply Parity.affine_size π stab (Parity.obstruction_proper e p hg) had hw le_rfl hz hz'
  simpa [Variable,Position,sq,mul_assoc] using ht

theorem Pass.wide (h : Pass L e g) (hb : 512 ≤ b) (hk : 3*m ≤ b^2)
    (hw : 1 ≤ w) (hw' : 2*m+1 ≤ 2*(t*w)) (hd : 6*(t*w) < threshold b)
    (hj : 2^64*(t*w) ≤ 3*m*b) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(3*(m:ℝ)^2+1) ≤ ↑(t*w)) (π : Parity.DepthFour (leaf g L) w s n) :
    Real.exp (z^w*t/2) ≤ 4*(s:ℝ) := by
  obtain ⟨v,p,hp,hc,hg⟩ := h K
  have hr : 3 ≤ b/8 := by omega
  have stab := Parity.obstruction_stable e p hr hd hg
  have had := hc.obstruction_admissible hp g hr (b/32)
  apply Parity.depth_four_size (e:=extendPoint e p) π stab zeroOn_le had hw' le_rfl hw hz hz'
  · simpa [Variable,Position,sq,mul_assoc] using ht
  · intro j h
    have aux := Parity.half_rank (j:=j) (r:=b/8) (G:=sampled (alwaysOn (Positions m))
      (restrictRows (embedLabel e p) (fun u w => g (v u) (v w)))) e p (by simpa using hb)
      (by simpa [Positions] using hk)
      (by simpa [Positions] using ((Nat.mul_le_mul_left (2^64) h).trans hj))
    rw [Fintype.card_fin] at aux
    exact aux hg

theorem Pass.field {F : Type} [Field F] [Fintype F] (h : Pass L e g)
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2) (hw : w = (Fintype.card F-1)*d)
    (hs : Blocks.Scale m b (Fintype.card F) w t z) (π : ResPC (inputs F g L) d n) :
    Real.exp (z^w*t/2) ≤ 4*(n:ℝ) := by
  obtain ⟨v,p,hp,hc,hg⟩ := h F
  exact Blocks.restricted_size hb hk hg (pin_leaf e p) (hc.pin_input hp g) π hw hs

end Ramsey.Encoding

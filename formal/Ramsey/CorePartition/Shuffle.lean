module
public import Ramsey.CorePartition.Domains
public import Ramsey.CorePartition.Uniform

/-! # Each fixed seed recovers the original label law after averaging the shuffles -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

open ReserveJanson (Index Token Placement)

variable {k q L : ℕ} {K : Fin k → Finset (Index k)} {T : Fin k → Finset (Fin q)}

def flipAt (T : Fin k → Finset (Fin q)) (i : Fin k) (u v : ↥(T i)) :
    Equiv.Perm (Shuffle T) :=
  Equiv.mulLeft (Function.update (1 : Shuffle T) i (Equiv.swap u v))

theorem flipAt_apply (i : Fin k) (u v : ↥(T i)) (x : Shuffle T) (w : ↥(T i)) :
    flipAt T i u v x i w = Equiv.swap u v (x i w) := by
  change (Function.update (1 : Shuffle T) i (Equiv.swap u v) * x) i w = _
  rw [Pi.mul_apply,Function.update_self,Equiv.Perm.mul_apply]

theorem flipAt_mem (a : Arrangement T K L) (i : Fin k) (u v : ↥(T i))
    (x : Shuffle T) (z : Token k L) :
    u.1 ∈ subdomain a i x z ↔ v.1 ∈ subdomain a i (flipAt T i u v x) z := by
  constructor
  · intro hu
    obtain ⟨n,hn,h⟩ := mem_image.mp hu
    have he : x i (a i (address (K i) z,n)) = u := Subtype.ext h
    refine mem_image.mpr ⟨n,hn,?_⟩
    change (flipAt T i u v x i (a i (address (K i) z,n))).1 = v.1
    rw [flipAt_apply,he,Equiv.swap_apply_left]
  intro hv
  obtain ⟨n,hn,h⟩ := mem_image.mp hv
  have he : flipAt T i u v x i (a i (address (K i) z,n)) = v := Subtype.ext h
  rw [flipAt_apply] at he
  have he' : x i (a i (address (K i) z,n)) = u :=
    (Equiv.swap u v).injective (he.trans (Equiv.swap_apply_left u v).symm)
  exact mem_image.mpr ⟨n,hn,congrArg Subtype.val he'⟩

def row (a : Arrangement T K L) (z : Token k L) (i : Fin k) (x : Shuffle T) (v : Fin q) : ℝ :=
  flat (domains a (fun _ => x) z) i v

theorem row_swap (a : Arrangement T K L) (z : Token k L) (i : Fin k)
    (u v : ↥(T i)) (x : Shuffle T) : row a z i x u.1 = row a z i (flipAt T i u v x) v.1 := by
  simp only [row,flat,domains,subdomain_card,flipAt_mem a i u v x z]

theorem flat_unique {I V : Type} [Fintype V] (U : I → Finset V) (i : I) (f : V → ℝ)
    (h : ∑ v, f v = 1) (hs : ∀ v, v ∉ U i → f v = 0)
    (he : ∀ u v : ↥(U i), f u.1 = f v.1) (v : V) : f v = flat U i v := by
  unfold flat
  by_cases hv : v ∈ U i
  · rw [ite_eq_left hv,eq_div_iff (Nat.cast_ne_zero.mpr
        (card_pos.mpr (show (U i).Nonempty from ⟨v,hv⟩)).ne'),mul_comm]
    have h' : (∑ u ∈ U i, f v) = ∑ u ∈ U i, f u :=
      sum_congr rfl fun u hu => he ⟨v,hv⟩ ⟨u,hu⟩
    rw [sum_const,nsmul_eq_mul] at h'
    exact h'.trans ((sum_subset (subset_univ _) fun u _ hn => hs u hn).trans h)
  rw [ite_eq_right hv, hs v hv]

theorem row_average (a : Arrangement T K L) (h : ∀ i, 0 < width T K L i)
    (z : Token k L) (i : Fin k) (v : Fin q) :
    (∑ x, CoreLocal.uniform (Shuffle T) x * row a z i x v) = flat T i v := by
  refine flat_unique T i (fun w => ∑ x, CoreLocal.uniform (Shuffle T) x * row a z i x w)
    ?_ ?_ ?_ v
  · rw [sum_comm]
    have hm (x : Shuffle T) : ∑ w, row a z i x w = 1 :=
      (flat_law (domains_nonempty a h (fun _ => x) z)).mass i
    simp only [← mul_sum,hm,mul_one,uniform_mass]
  · intro w hw
    refine sum_eq_zero fun x _ => ?_
    have hn : w ∉ subdomain a i x z := fun hmem => hw (subdomain_subset a i x z hmem)
    simp [row,flat,domains,hn]
  intro u w
  rw [← Equiv.sum_comp (flipAt T i u w)
    (fun x => CoreLocal.uniform (Shuffle T) x * row a z i x w.1)]
  refine sum_congr rfl fun x _ => ?_
  rw [row_swap a z i u w x]
  rfl

end Ramsey.CorePartition

module
public import Ramsey.Channel.Bias

/-! # Differentiating biased cube averages and counting pivotal coordinates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

def diff (i : I) (f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  f (update x i true) - f (update x i false)

def slope (f : (I → Bool) → ℝ) (p : ℝ) := ∑ i, avg p (diff i f)

private theorem factor (p : ℝ) (b : Bool) :
    HasDerivAt (fun t => mass t b) (if b then 1 else -1) p := by
  cases b
  · simpa [mass] using (hasDerivAt_id' p).const_sub 1
  simpa [mass] using hasDerivAt_id' p

theorem expand (p : ℝ) (f : (I → Bool) → ℝ) :
    avg p f = ∑ x, weight p x * f x := by
  unfold avg
  rw [Subsingleton.elim (fun a b : I => Classical.propDecidable (a = b) : DecidableEq I)
      (inferInstance : DecidableEq I)]

omit [Fintype I] in
theorem toggle_eq (i : I) (x : I → Bool) : toggle i x = update x i (!x i) := rfl

theorem russo (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (fun q => avg q f) (slope f p) p := by
  let m (x : I → Bool) (i : I) (t : ℝ) := mass t (x i)
  let z (x : I → Bool) (i : I) := if x i then (1:ℝ) else -1
  have hw (x : I → Bool) : HasDerivAt (fun q => weight q x)
      (∑ i, rest p i x * z x i) p :=
    HasDerivAt.fun_finsetProd (f:=m x) (f':=z x) (fun i _ => factor _ _)
  have hd := HasDerivAt.fun_sum (u:=univ) (A:=fun x q => weight q x * f x)
    (fun x _ => (hw x).mul_const (f x))
  suffices he : (∑ x, (∑ i, rest p i x * z x i) * f x) = slope f p by
    simp only [expand]
    rwa [he] at hd
  simp only [sum_mul,slope,expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply paired i
  intro x
  rw [weight_eq p i x,weight_eq p i (toggle i x),rest_toggle]
  have hi := update_eq_self i x
  cases e : x i <;> rw [e] at hi <;>
    simp [z,diff,toggle_eq,update_idem,e,mass,hi] <;> ring

theorem inside_eq (f : (I → Bool) → ℝ) (p : ℝ) :
    avg p (fun x => ∑ i, (f x - f (update x i false))) = p * slope f p := by
  rw [avg_sum p (fun i x => f x - f (update x i false)),slope,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [expand,expand,mul_sum]
  apply paired i
  intro x
  rw [weight_eq p i x,weight_eq p i (toggle i x),rest_toggle]
  have hi := update_eq_self i x
  cases e : x i <;> rw [e] at hi <;>
    simp [diff,toggle_eq,update_idem,e,mass,hi] <;> ring

omit [Fintype I] in
theorem delta_nonneg (f : (I → Bool) → ℝ) (hf : Monotone f) (i : I) (x : I → Bool) :
    0 ≤ diff i f x := by
  apply sub_nonneg.mpr
  exact hf ((update_le x i false (by cases x i <;> decide)).trans
    (le_update x i true (by cases x i <;> decide)))

theorem slope_nonneg (f : (I → Bool) → ℝ) (hf : Monotone f)
    (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ slope f p :=
  sum_nonneg fun i _ => sum_nonneg fun x _ => mul_nonneg (nonnegative hp x) (delta_nonneg f hf i x)

theorem avg_monotone (f : (I → Bool) → ℝ) (hf : Monotone f) :
    MonotoneOn (fun q => avg q f) (Set.Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun p _ => (russo _ p).continuousAt.continuousWithinAt
  · exact fun p _ => (russo _ p).differentiableAt.differentiableWithinAt
  exact fun p hp => (russo f p).deriv.symm ▸ slope_nonneg f hf (interior_subset hp)

theorem prob_derivative (f : (I → Bool) → Bool) (hf : Monotone f) (p : ℝ) :
    HasDerivAt (fun q => prob q f) (∑ i, influence p f i) p := by
  let g := bit ∘ f
  have he (i) : influence p f i = avg p (diff i g) := by
    apply congrArg (avg p)
    funext x
    exact abs_of_nonneg (delta_nonneg g (bit_mono.comp hf) i x)
  simp only [he]
  exact russo _ _

theorem prob_monotone (f : (I → Bool) → Bool) (hf : Monotone f) :
    MonotoneOn (fun q => prob q f) (Set.Icc 0 1) :=
  avg_monotone _ (bit_mono.comp hf)

end Ramsey.Channel

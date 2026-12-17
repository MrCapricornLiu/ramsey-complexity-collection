module
public import Ramsey.Implant.Solution
public import Ramsey.Spectrum.Primes

/-! # Prescribing the failing characteristics on a Ramsey graph -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024

theorem prime_solution : PrimeGoal := by
  intro b hb
  obtain ⟨n,hn,hfit⟩ := Spectrum.many_solution b hb
  let t := min n (Spectrum.dim b (b/32))
  refine ⟨t,?_,?_,?_⟩
  · unfold t
    rcases le_total n (Spectrum.dim b (b/32)) with h|h
    · rw [min_eq_left h]; exact hn
    · rw [min_eq_right h]; exact Nat.le_mul_of_pos_left _ (by positivity)
  · obtain ⟨P,hP,hc⟩ := exists_subset_card_eq ((min_le_right n _).trans (Spectrum.supply hb))
    refine ⟨P,hc,fun p hp => ⟨(Nat.mem_primesLE.mp (hP hp)).2,?_⟩⟩
    exact lt_of_le_of_lt ((Nat.mem_primesLE.mp (hP hp)).1)
      (Nat.pow_lt_pow_right (by decide) (by omega))
  intro m a hm e p hpin i J hi hj z
  apply le_trans _ (solution m a b hb hm e p hpin i J hi hj z)
  refine expect_le_expect fun g _ => flag_mono fun hn hr => hn ?_
  intro P hs hp
  have fits := hfit P (hs.trans (min_le_left _ _)) (fun d hd =>
    ⟨(hp _ hd).1.pos,(hp _ hd).2⟩)
  obtain ⟨A,he⟩ := Spectrum.sampling_solution b (b/32) P fits
  obtain ⟨h,hs',hn',_,_,ht⟩ := hr A
  exact ⟨h,hs',hn',fun F _ => (ht F).trans ((he F).trans (Spectrum.criterion hp F))⟩

end Ramsey.Implant

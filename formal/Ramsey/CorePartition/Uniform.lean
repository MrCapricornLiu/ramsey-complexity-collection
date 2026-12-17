module
public import Ramsey.CorePartition.Partition

/-! # The uniform bucket case and the exact type-size threshold -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem flat_law {I V : Type} [Fintype V] {T : I → Finset V}
    (h : ∀ i, (T i).Nonempty) : ProductLaw (flat T) := by
  refine ⟨fun i => ?_, fun i v => ?_⟩
  · have he : univ.filter (fun v => v ∈ T i) = T i := by ext; simp
    have hh : ((T i).card:ℝ) ≠ 0 := by exact_mod_cast (h i).card_pos.ne'
    simp only [flat,← sum_filter,he,sum_const,nsmul_eq_mul]
    rw [← mul_div_assoc,mul_one,div_self hh]
  unfold flat
  split_ifs <;> positivity

theorem uniform_restrict {I : Type} {q : ℕ} (hq : 0 < q) (T : I → Finset (Fin q)) :
    restrict (fun _ _ => 1/(q:ℝ)) T = flat T := by
  funext i v
  simp only [restrict,flat,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_div_div_cancel_right₀ (by positivity : (q:ℝ) ≠ 0)]
  by_cases hv : v ∈ T i <;> simp [hv]

theorem type_size {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (T : Finset (Fin q))
    (h : 9/(Fintype.card (Fin (3*m)):ℝ)^2 ≤ ∑ _ ∈ T, 1/(q:ℝ)) :
    q ≤ m^2 * T.card := by
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,sum_const,nsmul_eq_mul,← mul_div_assoc,
    mul_one,div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h' : (q:ℝ) ≤ (m:ℝ)^2 * T.card := by linarith only [h]
  exact_mod_cast h'

theorem uniform : UniformGoal := by
  intro ν hν
  obtain ⟨M,H,h⟩ := partition ν hν
  refine ⟨M,?_⟩
  filter_upwards [Filter.eventually_ge_atTop H, Filter.eventually_gt_atTop 0] with m hm hm'
  intro q hq A ha
  have hk : H ≤ Fintype.card (Fin (3*m)) := by rw [Fintype.card_fin]; omega
  have : NeZero (3*m) := ⟨by omega⟩
  have hp : ProductLaw (fun (_ : Fin (3*m)) (_ : Fin q) => 1/(q:ℝ)) := by
    refine ⟨fun _ => ?_,fun _ _ => by positivity⟩
    simp [hq.ne']
  obtain ⟨G,hG,g,E,D,T,hT,hp'⟩ := h hk hp ha
  rw [uniform_restrict hq T] at hp'
  exact ⟨G,hG,g,E,D,T,fun i => type_size hm' hq (T i) (hT i),hp'⟩

end Ramsey.CorePartition

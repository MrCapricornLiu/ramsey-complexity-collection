module
public import Ramsey.ReserveJanson.Storage
public import Ramsey.ReserveJanson.Spread
public import Ramsey.ReserveJanson.Result

/-! # All fixed records, with their own seed witnesses and bit readouts -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem Certified.distribution {k L s : ℕ} {J V B X : Type}
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq B]
    {F : Finset (Fin k × Fin k)} {key : Fin k × Fin k → V → V → B}
    {v : X → Fin k → V} {P r T δ : ℝ} (h : Certified J L F key v s P r T)
    (hr : (k : ℝ) * r ≤ 1 / 2) (he : budget k P r T ≤ δ) :
    Eligible (reserved F key v) δ := by
  obtain ⟨ho, hd, K, code, G, w, Q, hs, hc⟩ := h
  obtain ⟨hw,ht⟩ := eligible (Fin k) X V J B L F key v K code G w Q s P r T ho hd hs hc
    (by simpa only [Fintype.card_fin] using hr)
  rw [Fintype.card_fin] at ht
  exact ⟨mix G w, hw, ht.trans he⟩

theorem flag_le {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag, flag, ite_eq_left hp, ite_eq_left (h hp)]
  rw [flag, ite_eq_right hp]
  unfold flag
  split <;> norm_num

theorem book : BookGoal := by
  intro m k q L D left right hk hc J Ω B _ _ _ _ _ X _ F key v read s P r T δ hδ hr he
  obtain ⟨encode⟩ : Nonempty (Book D ↪ (Fin (bitCount m k q L) → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact header m k q L D left right hk hc
  let A (a : Book D) := reserved (F a) (key a) (v a)
  refine le_trans ?_ (coded X A read hδ encode)
  refine expect_le_expect fun ω _ => flag_le ?_
  rintro ⟨a,ha,hm⟩
  exact ⟨a,ha.distribution hr he,hm⟩

end Ramsey.ReserveJanson

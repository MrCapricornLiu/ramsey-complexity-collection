module
public import Ramsey.ReserveJanson.Frame
public import Ramsey.ReserveJanson.Storage

/-! # The number of concrete records

The two label tables cost at most 2m bits per slot. The spare bit per
ambient name in bitCount pays for all k cubed mask bits.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

abbrev Register (V : Type) (k q L : ℕ) := Book (Frame.detail V k q L)

variable {V : Type} {m k q L : ℕ}

theorem frame_card [Fintype V] (hv : Fintype.card V = 2 ^ m)
    (hb : k * q ≤ 2 ^ m) (hq : q + 1 ≤ 2 ^ m) (hk : k ^ 3 ≤ 2 ^ m) :
    Fintype.card (Frame V k q) ≤ 2 ^ (2 ^ m * (2 * m + 1) + 2 * k ^ 2 + 1) := by
  have table (z : ℕ) (hz : z ≤ 2 ^ m) : (z ^ q) ^ k ≤ 2 ^ (m * 2 ^ m) := by
    rw [← pow_mul, pow_mul (2 : ℕ) m, Nat.mul_comm q]
    exact (Nat.pow_le_pow_left hz _).trans (Nat.pow_le_pow_right (by positivity) hb)
  have mask : (2 ^ (k * k)) ^ k ≤ 2 ^ (2 ^ m) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((by ring : k * k * k = k ^ 3).le.trans hk)
  simp only [Frame, Index, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (m * 2 ^ m) *
        (2 ^ (k * k) * (2 * (2 ^ (2 ^ m) * 2 ^ (m * 2 ^ m)))) :=
      Nat.mul_le_mul (table _ hv.le) (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul mask (table _ hq))))
    _ ≤ _ := by
      rw [← pow_add (2 : ℕ) (2 ^ m), ← pow_succ', ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.zero_le (k ^ 2)]

private theorem storage_any {H I Y : Type} [Fintype H] [Fintype I] [Fintype Y]
    {D : Matrix H I Y} {left right : H → I × I → Y → Option (Fin L)}
    (hc : Compatible q L D left right) (i : Fintype (Book D)) :
    @Fintype.card _ i ≤ Fintype.card H * 2 ^ (Fintype.card I ^ 2 * (q ^ 2 / L)) := by
  obtain ⟨t,ht⟩ : ∃ t : Fintype (Book D), @Fintype.card _ t ≤
      Fintype.card H * 2 ^ (Fintype.card I ^ 2 * (q ^ 2 / L)) :=
    ⟨_, (storage H I Y q L D left right hc).2.2⟩
  rwa [Subsingleton.elim i t]

theorem register_card [Fintype V] (hv : Fintype.card V = 2 ^ m)
    (hb : k * q ≤ 2 ^ m) (hq : q + 1 ≤ 2 ^ m) (hk : k ^ 3 ≤ 2 ^ m) (hL : 0 < L) :
    Fintype.card (Register V k q L) ≤ 2 ^ bitCount m k q L := by
  have ht := storage_any (Frame.compatible V k q hL) inferInstance
  rw [Fintype.card_fin] at ht
  rw [bitCount, pow_add]
  exact ht.trans (Nat.mul_le_mul_right _ (frame_card hv hb hq hk))

end Ramsey.ReserveJanson

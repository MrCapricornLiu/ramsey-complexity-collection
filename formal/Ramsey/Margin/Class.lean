module
public import Ramsey.Margin.Slack
public import Ramsey.Margin.Shuffle

/-! # Charge a denser class whenever fewer anchors are pinned -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Margin
open Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ} {J : Finset ι}

def risk (r : ℕ) (H : Family ι (Vert b)) : ℝ :=
  flag (¬ ∀ (F : Type) [Field F], ∀ S : Finset ι, S.card ≤ r →
    Regular (rm F (b/32)) H S)

theorem random_class (q : Pattern J) :
    (𝔼 p : Pair J (Vert b), flag (misses q p)) =
      𝔼 a : Sample ι (Vert b) (Unit × Pattern J),
        risk ((holes q).card+1) (sampled (mark (alwaysOn ι) univ (accepts q)) a) := by
  rw [← sample_thin,← univ_product_univ,expect_product]
  let f := fun a : Sample ι (Vert b) Unit =>
    𝔼 M : Mask ι (Vert b) (Pattern J),
      risk ((holes q).card+1) (thin (sampled (alwaysOn ι) a) univ (accepts q) M)
  rw [←expect_restrictRows (@Prod.mk ι (Vert b)) (fun _ _ h => h) f]
  apply expect_congr rfl
  intro g _
  apply expect_congr rfl
  intro M _
  have eq : active (graph g) (monochrome q M) = thin (graph g) univ (accepts q) M := by
    unfold active thin
    congr 1
    funext S x
    simp [monochrome]
  change risk ((holes q).card+1) (active (graph g) (monochrome q M)) = risk ((holes q).card+1) (thin (graph g) univ (accepts q) M)
  rw [eq]

theorem sampling (hb : 512 ≤ b) {r : ℕ} (hr : r ≤ b/8)
    (Y : Type) [Fintype Y] [Nonempty Y] (P : ι → Y → Prop)
    (hp : ∀ i, (2:ℝ)^r/2^(b/8+1) ≤ rate (P i)) :
    (𝔼 a : Sample ι (Vert b) Y, risk r (sampled P a)) ≤ bill b (Fintype.card ι) := by
  have hc (F : Type) [Field F] : Controls ι (rm (β := Fin b) F (b/32))
      (2*2^(b-b/32-1)) (↑(2^(b/4):ℕ)) ((2^b)^Fintype.card ι) := by
    simpa only [Fintype.card_fin] using Scale.controls ι (Fin b) F (by simpa)
  have hn := (hc ℚ).npos
  have he := Scale.loss_nonneg b (b/8+1) (2^(b-b/32-1)) (2^(b/4))
    (Simultaneous.count ι (Fin b)) (b/8) hn
  simp only [Simultaneous.count,Fintype.card_fin] at he
  apply Simultaneous.all_union _ he
  intro S hs i hi D hd
  have hpos : 0 ≤ (2:ℝ)^S.card / 2^(b/8+1) := by positivity
  have hrate (j) : (2:ℝ)^S.card / 2^(b/8+1) ≤ rate (P j) := by
    refine le_trans ?_ (hp j)
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)
  have hh := Scale.detect (b:=b) (r:=b/8+1) (by omega) (by omega)
    (fun F _ => hc F) S (by omega) Y P i hi
    ((div_le_self hpos (by simp)).trans (hrate i)) (fun j _ => hrate j) D hd
  simp only [Simultaneous.count,Fintype.card_fin] at hh
  exact hh.trans (Scale.loss_mono _ _ _ _ _ hn (hs.trans hr))

theorem one_bound (hb : 512 ≤ b) (hk : Fintype.card ι ≤ b^2) (hj : J.card+1 = b/8)
    (q : Pattern J) :
    (𝔼 p : Pair J (Vert b), flag (misses q p)) ≤ Real.exp (-(Scale.exponent b / 2)) := by
  rw [random_class]
  refine (sampling hb (by have := holes_le q; omega) _ _ ?_).trans (numeric hb hk)
  intro i
  have hu : rate (alwaysOn ι i) = 1 := by simp [rate,alwaysOn,flag]
  rw [rate_mark,ite_eq_left (mem_univ _),hu,one_mul,← hj]
  exact active_rate q

end Ramsey.Margin

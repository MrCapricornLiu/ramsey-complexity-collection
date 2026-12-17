module
public import Ramsey.Mass.Rate
public import Ramsey.Mass.Avoid

@[expose] public section

/-! # Deterministic reduction to two tests on the original graph -/

noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Finset
namespace Ramsey.Mass

variable {m : ℕ}

def verified (g : RG m) (c : Bool) : Prop :=
  Pseudo (fun x y => x ≠ y ∧ edge g x y = c) (tol m) (steps m)

theorem verified.avoids {g : RG m} {c : Bool} (hv : verified g c) (hm : 65536 ≤ m) :
    Avoids g c ((m:ℝ)^2/2^31) := by
  have hK : 1 ≤ scale m := by linarith [(scale_small hm).2]
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  intro D hsym hal hs
  refine Pseudo.assignment hv (tol_pos m) (enough_steps m)
    (one_le_pow₀ hK (n:=2)) hK (by positivity : 0 < (m:ℝ)/4096)
    (scale_exp hm) ?_ hsym hal ?_
  · rw [Fintype.card_fin]
    push_cast
    exact fit hm
  rw [Fintype.card_fin]
  push_cast
  exact density hm hs

def Embeds (m : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  ∀ h : RG m, simple h = G → ∀ c, Avoids h c ((m:ℝ)^2/2^31)

theorem all_embeddings (hm : 65536 ≤ m)
    (h : ∀ c, (𝔼 g : RG m, flag (¬verified g c)) ≤ (1/2:ℝ)^m) :
    (𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m), Embeds m (reindex u G))) ≤
      2*(1/2:ℝ)^m := by
  rw [← expect_simple]
  refine le_trans (flag_union_bound _ (fun c g => ¬verified g c) ?_ h) (by simp)
  intro g hf
  by_contra! hv
  exact hf fun u a he c => ((hv c).avoids hm).relabel u he

end Ramsey.Mass

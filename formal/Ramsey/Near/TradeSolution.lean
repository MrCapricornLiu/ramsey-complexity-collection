module
public import Ramsey.Near.TradeCost
public import Ramsey.Window.Solution

/-! # The common event does not depend on the choice of test degree -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Ramsey.Near.Tradeoff

variable {m t : ℕ}

open BinaryRamsey

theorem good {h : ℕ} {G : SimpleGraph (Vert m)} (he : Mass.Embeds m G)
    (hu : Unsat G) (hr : ∀ g : RG m, simple g = G → Local.NoLocal g (m-h)) :
    Good m h G := by
  obtain ⟨g,rfl⟩ := representative G
  obtain ⟨u,_,hmin,_⟩ := Core.least_exists g hu
  have hl : m^2*(2^m)^2 < 2^32*u := by
    obtain ⟨U,rfl,hi,hn⟩ := hmin.1
    by_contra! hs
    obtain ⟨a,_,ha⟩ := (he g rfl false).small_satisfiable U hi hs
    exact hn ⟨a,ha⟩
  refine ⟨hu,u,hmin,hl,?_⟩
  intro a ha t hp hh ht
  obtain ⟨w,hw,hw',_⟩ := Core.least_exists a (ha.symm ▸ hu)
  rw [ha] at hw'
  obtain rfl := hmin.unique hw'
  exact all_costs hw hl (hr a ha) hp hh ht

theorem finite (hm : 65536 ≤ m) : risk m (Local.gap m) ≤ 4 * (1/2:ℝ)^m := by
  refine le_trans ?_ (Mass.joint hm)
  apply expect_le_expect
  intro G _
  apply flag_mono
  intro hb hg
  exact hb fun u => good (hg u).1 (hg u).2.1 (fun g he => ((hg u).2.2 g he).1)

theorem broad (hm : 65536 ≤ m) {e κ : ℝ} (h : Window.Estimates m e κ) :
    risk m (Window.bits m + 2) ≤ 4 * (1/2:ℝ)^m := by
  have hb := add_le_add (Mass.embeddings hm) (Window.universal_at (by omega) h)
  rw [← expect_add_distrib] at hb
  refine le_trans ?_ (hb.trans_eq (by ring))
  apply expect_le_expect
  intro G _
  by_cases he : ∀ u : Equiv.Perm (Vert m), Mass.Embeds m (reindex u G)
  · by_cases hw : Window.Uniform G
    · have hs := fun u => good (he u) (hw u).1
        (h:=Window.bits m + 2) (fun g hag => ((hw u).2 g hag).1)
      simp [flag,he,hw,hs]
    unfold flag; split_ifs <;> norm_num
  unfold flag; split_ifs <;> norm_num

theorem solution : Goal := by
  refine ⟨fun _ hm => finite hm,?_⟩
  filter_upwards [Filter.eventually_ge_atTop 65536,Window.estimates] with m hm he
  obtain ⟨e,κ,h⟩ := he
  exact broad hm h

end Ramsey.Near.Tradeoff

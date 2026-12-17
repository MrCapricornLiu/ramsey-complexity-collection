module
public import Ramsey.Slice.Embed
public import Ramsey.Slice.Room

/-! # A two-sided Ramsey example with nearly quadratic excess -/

@[expose] public section
noncomputable section
open scoped Classical
open Function BinaryRamsey Finset
namespace Ramsey.Slice

variable {m l : ℕ} {I J X B A : Type} [Fintype B] [DecidableEq B] [Fintype I]
  [Fintype J] [DecidableEq J] [Fintype X] [Fintype A]

theorem assemble (D : Design I J X B A l)
    (hm : 2^24 ≤ m) (hi : Fintype.card I + Fintype.card J + 1 = 3*m)
    (hj : Fintype.card J = scale m) (hx : Fintype.card X = 2^(64*scale m))
    (ha : Fintype.card A ≤ 1026*scale m)
    (hb : 2 + l + 2*(Fintype.card J + Fintype.card B) ≤ m-2)
    (hn : Fintype.card (Block I J X B) ≤ 2^m) :
    ∃ G : SimpleGraph (Vert m), ∀ e : Equiv.Perm (Vert m), Large (reindex e G) := by
  let V := Fin (2^m - Fintype.card (Block I J X B))
  obtain ⟨P,hp⟩ := padding V (by omega : 1 ≤ m) (by simp [V])
  let U := Block I J X B ⊕ V
  let H : SimpleGraph U := together D.link P (fun _ _ h => D.reverse h) D.loop
  have hh : ∀ S b, Hom H.Adj S b → S.card < 3*m := by
    apply detach (F:=D.link) (P:=P) _ _ hp (by omega)
    · exact fun S hs => lt_of_le_of_lt (Design.clique hs) (by omega)
    exact fun S hs => (Design.independent hs).le.trans hb
  have hU : Fintype.card (Vert m) = Fintype.card U := by
    unfold U V Vert
    rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le hn,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool]
  let e := Fintype.equivOfCardEq hU
  exact ⟨H.comap e,fun u => on_copy D hm hi hj hx ha H hh Sum.inl
    (fun _ _ h => h) (u.trans e)⟩

theorem solution : Goal := by
  intro m hm
  obtain ⟨h₁,h₂,_⟩ := scale_bounds hm
  obtain ⟨D⟩ := design m (show 1 ≤ scale m by omega)
  refine assemble D hm ?_ (Fintype.card_fin _) ?_ ?_ ?_ (block_room hm)
  · rw [Fintype.card_fin]; exact rows hm
  · simp [Label]
  · simp only [Bits,Aux,Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin]
    omega
  · simp only [Active,Fintype.card_fin]
    omega

end Ramsey.Slice

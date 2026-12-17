module
public import Ramsey.CliqueLift.Goal

/-! # Two nested partitions on each intermediate colouring -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

variable {V W Z : Type} {k q p B j N : ℕ} {U : Finset (Fin k)}
    {e : V → V → Fin k} {c : Fin k}

theorem Mono.subset {S T : Finset V} (h : Mono e c S) (ht : T ⊆ S) : Mono e c T :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem Mono.image {S : Finset W} (f : W → V)
    (h : Mono (fun x y => e (f x) (f y)) c S) : Mono e c (S.image f) := by
  intro u hu v hv huv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact h x hx y hy (fun eq => huv (congrArg f eq))

theorem Capped.pull (h : Capped e q) (f : W ↪ V) :
    Capped (fun x y => e (f x) (f y)) q := by
  intro c S hm
  rw [← card_image_of_injective S f.injective]
  exact h c _ (Mono.image f hm)

theorem Partition.pull {L : Fin k → V → Z} (h : Partition e p L) (f : W ↪ V) :
    Partition (fun x y => e (f x) (f y)) p (fun c x => L c (f x)) := by
  intro c S hm z hz
  rw [← card_image_of_injective S f.injective]
  refine h c _ (Mono.image f hm) z ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hz y hy

/-- For colours outside U the coarse label is zero, so these colours
retain cap q. The fine label is a pair, with second component in Fin B. -/
structure Stage (k q p B j : ℕ) (U : Finset (Fin k)) (V : Type) where
  edge : V → V → Fin k
  tag : Fin k → V → Fin (j+1)
  old : Fin k → V → Fin B
  symm : ∀ x y, edge x y = edge y x
  cap : Capped edge (q+p)
  coarse : Partition edge q tag
  fine : Partition edge p (fun c x => (tag c x, old c x))
  outside : ∀ c, c ∉ U → ∀ x, tag c x = 0

def Stage.label (A : Stage k q p B j U V) (c : Fin k) (x : V) :=
  (A.tag c x,A.old c x)

def Stage.pull (A : Stage k q p B j U V) (f : W ↪ V) : Stage k q p B j U W where
  edge x y := A.edge (f x) (f y)
  tag c x := A.tag c (f x)
  old c x := A.old c (f x)
  symm x y := A.symm (f x) (f y)
  cap := A.cap.pull f
  coarse := A.coarse.pull f
  fine := A.fine.pull f
  outside c hc x := A.outside c hc (f x)

theorem start (h : Built k q p B N) (U : Finset (Fin k)) :
    Nonempty (Stage k q p B 0 U (Fin N)) := by
  obtain ⟨e,he,hq,L,hp⟩ := h
  refine ⟨⟨e,fun _ _ => 0,L,he,?_,?_,?_,fun _ _ _ => rfl⟩⟩
  · exact fun c S hS => (hq c S hS).trans (Nat.le_add_right _ _)
  · exact fun c S hS _ _ => hq c S hS
  intro c S hS z hz
  exact hp c S hS z.2 (fun x hx => congrArg Prod.snd (hz x hx))

theorem Stage.finish (A : Stage k q p B j U (Fin N)) :
    Built k (q+p) q (j+1) N :=
  ⟨A.edge,A.symm,A.cap,A.tag,A.coarse⟩

end Ramsey.CliqueLift

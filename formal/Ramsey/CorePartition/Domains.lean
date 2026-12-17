module
public import Ramsey.CorePartition.Coding

/-! # Equal blocks inside each type domain -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

open ReserveJanson (Index Token Placement)

variable {k q L : ℕ} {K : Fin k → Finset (Index k)} {T : Fin k → Finset (Fin q)}

abbrev Arrangement (T : Fin k → Finset (Fin q)) (K : Fin k → Finset (Index k)) (L : ℕ) :=
  ∀ i, Slot (K i) L (width T K L i) ↪ ↥(T i)

abbrev Shuffle (T : Fin k → Finset (Fin q)) := ∀ i, Equiv.Perm ↥(T i)

theorem arrange (T : Fin k → Finset (Fin q)) (K : Fin k → Finset (Index k)) (L : ℕ) :
    Nonempty (Arrangement T K L) := by
  have h (i : Fin k) : Nonempty (Slot (K i) L (width T K L i) ↪ ↥(T i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_div_le _ _
  exact ⟨fun i => Classical.choice (h i)⟩

def locate (a : Arrangement T K L) (i : Fin k) (x : Shuffle T) :
    Slot (K i) L (width T K L i) ↪ Fin q :=
  ((a i).trans (x i).toEmbedding).trans (Function.Embedding.subtype (· ∈ T i))

def address (K : Finset (Index k)) (z : Token k L) : ↥K → Fin L := fun j => z j.1

def subdomain (a : Arrangement T K L) (i : Fin k) (x : Shuffle T)
    (z : Token k L) : Finset (Fin q) :=
  univ.image (fun n => locate a i x (address (K i) z,n))

def domains (a : Arrangement T K L) (σ : Fin k → Shuffle T) (z : Token k L)
    (i : Fin k) : Finset (Fin q) := subdomain a i (σ i) z

theorem subdomain_card (a : Arrangement T K L) (i : Fin k) (x : Shuffle T) (z : Token k L) :
    (subdomain a i x z).card = width T K L i := by
  have he : Function.Injective (fun n => locate a i x (address (K i) z,n)) :=
    fun _ _ h => (Prod.mk.inj ((locate a i x).injective h)).2
  rw [subdomain,card_image_of_injective _ he,card_univ,Fintype.card_fin]

theorem subdomain_subset (a : Arrangement T K L) (i : Fin k) (x : Shuffle T) (z : Token k L) :
    subdomain a i x z ⊆ T i := by
  intro v hv
  obtain ⟨n,_,rfl⟩ := mem_image.mp hv
  exact ((x i) (a i (address (K i) z,n))).2

theorem subdomain_pins (a : Arrangement T K L) (hL : 0 < L)
    (i : Fin k) (x : Shuffle T) (z : Token k L) (v : Fin q) (hv : v ∈ subdomain a i x z) :
    active (locate a i x) v ∧ ∀ j ∈ K i, z j = letter hL (locate a i x) v j := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp hv
  refine ⟨⟨_,rfl⟩,fun j hj => ?_⟩
  exact (letter_image hL (locate a i x) (address (K i) z,n) ⟨j,hj⟩).symm

theorem domains_nonempty (a : Arrangement T K L) (h : ∀ i, 0 < width T K L i)
    (σ : Fin k → Shuffle T) (z : Token k L) (i : Fin k) : (domains a σ z i).Nonempty := by
  rw [← card_pos,domains,subdomain_card]
  exact h i

end Ramsey.CorePartition

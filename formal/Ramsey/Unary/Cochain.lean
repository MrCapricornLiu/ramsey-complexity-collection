module
public import Ramsey.Gate

@[expose] public section
/-! # The augmented alternating deletion operator

A cochain uses just the lists of a specified length. Values at other
lengths may be chosen arbitrarily. Repeated labels are allowed.
-/
noncomputable section
namespace Ramsey.Unary

variable {V M N : Type} [AddCommGroup M] [AddCommGroup N]

def diff (f : List V → M) (l : List V) : M :=
  List.rec (motive := fun _ => (List V → M) → M)
    (fun _ => 0) (fun v vs ih g => g vs - ih (fun a => g (v :: a))) l f

@[simp] theorem diff_nil (f : List V → M) : diff f [] = 0 := rfl
theorem diff_cons (f : List V → M) (v : V) (l : List V) :
    diff f (v :: l) = f l - diff (fun l => f (v :: l)) l := rfl

theorem diff_sub (f g : List V → M) (l : List V) :
    diff (fun l => f l - g l) l = diff f l - diff g l := by
  induction l generalizing f g with
  | nil => simp
  | cons v l ih =>
    rw [diff_cons, diff_cons f, diff_cons g, ih (fun l => f (v :: l)) (fun l => g (v :: l))]
    abel

theorem diff_diff (f : List V → M) (l : List V) : diff (diff f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    rw [diff_cons, show (fun k => diff f (v :: k)) =
      (fun k => f k - diff (fun a => f (v :: a)) k) from
      funext fun k => diff_cons f v k, diff_sub, ih, sub_zero, sub_self]

theorem diff_map (f : List V → M) (u : M → N) (uz : u 0 = 0)
    (us : ∀ x y, u (x - y) = u x - u y) (l : List V) :
    diff (fun k => u (f k)) l = u (diff f l) := by
  induction l generalizing f with
  | nil => exact uz.symm
  | cons v l ih =>
    rw [diff_cons, diff_cons f, us, ih (fun k => f (v :: k))]

/-- A varying cone apex can be chosen independently at each evaluation. -/
theorem diff_cone {D F : Type} [AddCommGroup F]
    (f : List V → D → F) (a : D → V) (l : List V) (x : D) :
    f l x - diff (fun k y => f (a y :: k) y) l x = diff f (a x :: l) x := by
  have ev : ∀ (g : List V → D → F), diff (fun k => g k x) l = diff g l x :=
    fun g => diff_map g (fun h => h x) rfl (fun _ _ => rfl) l
  rw [diff_cons, Pi.sub_apply, ← ev, ← ev]

/-- Subtraction of faces stays inside a fixed additive subgroup. -/
theorem diff_mem {F : Type} [Field F] [Module F M] (S : Submodule F M)
    (f : List V → M) (l : List V)
    (hyp : ∀ k : List V, k.length + 1 = l.length → k ⊆ l → f k ∈ S) :
    diff f l ∈ S := by
  induction l generalizing f with
  | nil => exact S.zero_mem
  | cons v l ih =>
    rw [diff_cons]
    refine S.sub_mem (hyp _ rfl (List.subset_cons_of_subset v (List.Subset.refl l))) ?_
    apply ih
    intro k h hk
    apply hyp
    · simp only [List.length_cons]
      omega
    · exact List.cons_subset_cons v hk

end Ramsey.Unary

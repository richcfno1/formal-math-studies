import Charges
import Info
import BitDefs

namespace BlockBound
open Finset
variable {Ω A B : Type} [Fintype Ω] [DecidableEq A] [DecidableEq B]

theorem info_same [Nonempty Ω] (f : Ω → A) (g : Ω → B)
    (eq : ∀ x y, f x = f y ↔ g x = g y) : info f = info g :=
  le_antisymm (info_mono f g fun x y => (eq x y).mpr) (info_mono g f fun x y => (eq x y).mp)

theorem rate_mul (f : Ω → A) (b : Ω → Bool) (z : Ω × Ω) :
    rate (fun u : Ω × Ω => (f u.1, f u.2)) (fun u => b u.1 && b u.2) z =
      rate f b z.1 * rate f b z.2 := by
  have h : count (fun u : Ω × Ω => (f u.1, f u.2)) (f z.1, f z.2) =
      count f (f z.1) * count f (f z.2) := by
    unfold count
    rw [← card_product]
    congr 1
    ext p
    simp
  have q : count (fun u : Ω × Ω => ((f u.1,f u.2), b u.1 && b u.2)) ((f z.1,f z.2),true) =
      count (fun u => (f u,b u)) (f z.1,true) * count (fun u => (f u,b u)) (f z.2,true) := by
    unfold count
    rw [← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_product,
      Bool.and_eq_true]
    tauto
  unfold rate
  rw [h, q, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- Knowing both input histories refines knowing just the output history. -/
theorem refine_bit [Nonempty Ω] (f : Ω → A) (g : Ω → B) (b : Ω → Bool)
    (h : ∀ x y, f x = f y → g x = g y) :
    info (fun x => (f x,b x)) - info f ≤ info (fun x => (g x,b x)) - info g := by
  let snd := fun x : Ω => ((none : Option A),g x,b x)
  let start := fun x : Ω => ((none : Option A),g x,false)
  let fst' := fun x => (some (f x),g x,false)
  let tag' := fun x => (some (f x),g x,b x)
  have l := charge_refine start fst' snd tag' (by simp [start,fst'])
    (by simp [start,snd]; grind) (by simp [fst',snd,tag']; grind)
  have h1 : info tag' = info (fun x => (f x,b x)) := by
    apply info_same
    intro x y
    simp [tag']
    exact fun e _ => h _ _ e
  have h2 : info fst' = info f := by
    apply info_same
    intro x y
    simp [fst']
    exact h x y
  have h3 : info snd = info (fun x => (g x,b x)) := by
    apply info_same
    simp [snd]
  have h4 : info start = info g := by
    apply info_same
    simp [start]
  rw [h1,h2,h3,h4] at l
  exact l

end BlockBound

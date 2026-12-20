import Intermediate.IGridMarkers
namespace IGrid

variable {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
variable {m A h B k D : Nat}

def spinN (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d+1, x => spinN m d (spin m x)

def orbit (u d : Nat) : Nat :=
  6*u + (if d%4=0 then 3 else if d%4=1 then 5 else if d%4=2 then 4 else 2)

theorem spin_groupN (m x d : Nat) : spinN m d x / 6 = x/6 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [spinN,ih,spin_group]

theorem spin_orbit (u d : Nat) (hu : u<m) :
    spin m (orbit u d) = orbit u (d+1) := by
  unfold spin orbit
  repeat' first | omega | split

theorem spinN_orbit (u d a : Nat) (hu : u<m) :
    spinN m d (orbit u a) = orbit u (a+d) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [spinN,spin_orbit _ _ hu,ih,show a+1+d = a+(d+1) by omega]

theorem spinN_bound (sh : Grid.Shape m A h) {x : Nat} (d : Nat) (hx : x ≤ A) :
    spinN m d x ≤ A := by
  induction d generalizing x with
  | zero => exact hx
  | succ d ih => exact ih (spin_bound sh hx)

namespace Regular

variable (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h)

include G sh in
theorem at_weight {a d x : Nat} (lo : k≤a) (hi : a+d≤k+D) (hx : x≤A) :
    P (a+d) x = P a (spinN m (weight mask (x/6) a d) x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc,G.step _ _ (by omega) (by omega) hx,weight]
    cases hm : mask (a+d) (x/6)
    · exact ih (by omega) hx
    · rw [ite_eq_left rfl,ih (by omega) (spin_bound sh hx),spin_group]
      rfl

theorem even_weight (mask : Nat→Nat→Bool) (a d u : Nat)
    (on : ∀ v, mask v u = true) : weight mask u a d = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [weight,on,ite_eq_left rfl,ih]

include G sh in
theorem move {a d u : Nat} (lo : k≤a) (hi : a+d≤k+D) (hu : u<m)
    (w : (weight mask u a d)%4 ≠ 0) :
    P a (6*u+3) ≠ P (a+d) (6*u+3) := by
  intro e
  have := sh.low
  have lim : 6*u+3≤A := by omega
  rw [G.at_weight sh lo hi lim,show (6*u+3)/6=u by omega] at e
  have h1 := G.inj _ _ _ lim (spinN_bound sh _ lim) e
  have h2 := spinN_orbit u (weight mask u a d) 0 hu
  rw [show orbit u 0 = 6*u+3 by simp [orbit],Nat.zero_add,← h1] at h2
  unfold orbit at h2
  repeat' first | omega | split at h2

include G sh in
theorem move_even {a d u : Nat} (lo : k≤a) (hi : a+d≤k+D) (hu : u<m)
    (eu : u%2=0) (nd : d%4 ≠ 0) :
    P a (6*u+3) ≠ P (a+d) (6*u+3) := by
  apply G.move sh lo hi hu
  rw [even_weight mask a d u (fun v => G.evens v u hu eu)]
  exact nd

include G sh in
theorem move_four (gs : Guards m A mask) {a u : Nat}
    (lo : k≤a) (hi : a+4≤k+D) (hu : u<m) (f : u=1 ∨ u=2*(m/4)+1) :
    P a (6*u+3) ≠ P (a+4) (6*u+3) := by
  apply G.move sh lo hi hu
  simp only [weight,gs.four _ _ f,decide_eq_true_eq]
  repeat' first | omega | split

end Regular

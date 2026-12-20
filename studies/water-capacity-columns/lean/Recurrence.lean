import Canonical

/-! Separate the first unspecified slot into low and high cases.
In the latter case exchange it with the last unspecified slot. -/
namespace Water
open Finset
open scoped Classical
variable {N m d r k : ℕ} {w : Weight (N+1) m}

def plus (d r k : ℕ) (i : Fin (N+1)) (f : Word (N+1) m) :=
  pattern d r k f ∧ high f (Fin.last N) d i

theorem low (f : Word (N+1) m) (d r k : ℕ) (h : r < N+1) :
    pattern d (r+1) k f ↔ pattern d r k f ∧ ¬high f (Fin.last N) d ⟨r,h⟩ := by
  constructor
  · intro l
    exact ⟨⟨fun j p => l.1 j (by omega),l.2⟩,l.1 _ (Nat.lt_succ_self _)⟩
  · rintro ⟨l,u⟩
    refine ⟨?_,l.2⟩
    intro j v
    by_cases e : j.val = r
    · rwa [show j = ⟨r,h⟩ from Fin.ext e]
    · exact l.1 j (by omega)

theorem upper (f : Word (N+1) m) (d r k : ℕ) (h : k < N) :
    pattern d r (k+1) f ↔ plus d r k ⟨N-1-k,by omega⟩ f := by
  constructor
  · intro l
    exact ⟨⟨l.1,fun j p q => l.2 j p (by omega)⟩,l.2 _ (by simp; omega) (by simp; omega)⟩
  · rintro ⟨l,u⟩
    refine ⟨l.1,?_⟩
    intro j v b
    by_cases e : j.val = N-1-k
    · rwa [show j = ⟨N-1-k,by omega⟩ from Fin.ext e]
    · exact l.2 j v (by omega)

theorem untouched (f : Word (N+1) m) (d r k : ℕ) (p : r+k < N) :
    let x : Fin (N+1) := ⟨r,by omega⟩
    let y : Fin (N+1) := ⟨N-1-k,by omega⟩
    plus d r k x f ↔ plus d r k y (f ∘ Equiv.swap x y) := by
  intro x y
  have z : Equiv.swap x y (Fin.last N) = Fin.last N := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [x,y,Fin.ext_iff] <;> omega
  have u (j : Fin (N+1)) (v : j.val < r ∨ N ≤ j.val+k) :
      Equiv.swap x y j = j := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [x,y,Fin.ext_iff] <;> omega
  unfold plus pattern
  simp only [high_perm,z,Equiv.swap_apply_right]
  constructor <;> rintro ⟨⟨l,h⟩,t⟩ <;> refine ⟨⟨?_,?_⟩,t⟩
  · intro j hj
    simpa only [u j (.inl hj)] using l j hj
  · intro j hj a
    simpa only [u j (.inr a)] using h j hj a
  · intro j hj
    simpa only [u j (.inl hj)] using l j hj
  · intro j hj a
    simpa only [u j (.inr a)] using h j hj a

theorem recurrence (a : Exchangeable w) (d : ℕ) (p : r+k < N) :
    A w d r k = A w d (r+1) k + A w d r (k+1) := by
  let x : Fin (N+1) := ⟨r,by omega⟩
  let y : Fin (N+1) := ⟨N-1-k,by omega⟩
  have hi : mass w (plus d r k x) = A w d r (k+1) := by
    apply mass_eq a (Equiv.swap x y)
    intro f
    rw [upper _ _ _ _ (by omega)]
    exact untouched f d r k p
  rw [← hi]
  unfold A mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  rw [low f _ _ _ (by omega)]
  by_cases l : high f (Fin.last N) d x <;> simp [plus,l,show (⟨r,by omega⟩ : Fin (N+1)) = x by rfl]

theorem pattern_pos (a : ∀ f, 0 < w f) (h : 0 < d) (l : d < m) (p : r+k ≤ N) :
    0 < A w d r k := by
  apply mass_pos a
  let f : Word (N+1) m := fun j =>
    if j.val < N ∧ N ≤ j.val + k then ⟨d,l⟩ else ⟨0,by omega⟩
  refine ⟨f,?_,?_⟩
  · intro j v
    have e : ¬ N ≤ j.val + k := by omega
    simp [high,height,f,e]
    omega
  · intro j u v
    simp [high,height,f,u,v]
    omega

end Water

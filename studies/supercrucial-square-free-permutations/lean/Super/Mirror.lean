import Super.Basic

namespace Super

def mirror (H n : Nat) (w : Seq) (i : Nat) := H - w (n-1-i)
def Bound (H n : Nat) (w : Seq) := ∀ i, i<n → w i ≤ H

variable {n r H K s p : Nat} {w q : Seq}

theorem mirror_cmp (h : Bound H n w) {i j : Nat} (hi : i<n) (hj : j<n) :
    cmp (mirror H n w) i j = cmp w (n-1-j) (n-1-i) := by
  have := h (n-1-i) (by omega)
  have := h (n-1-j) (by omega)
  unfold cmp mirror
  simp only [decide_eq_decide]
  omega

theorem mirror_inj (h : Bound H n w) (d : Distinct w n) : Distinct (mirror H n w) n := by
  intro i j hi hj e
  unfold mirror at e
  have := h (n-1-i) (by omega)
  have := h (n-1-j) (by omega)
  have := d (n-1-i) (n-1-j) (by omega) (by omega) (by omega)
  omega

theorem Sq.rev (g : Sq w s p) (b : Bound H n w) (h : s+2*p≤n) :
    Sq (mirror H n w) (n-(s+2*p)) p := by
  intro i j hi hj
  rw [mirror_cmp b (by omega) (by omega), mirror_cmp b (by omega) (by omega)]
  have a (u : Nat) (hu : u<p) : n-1-(n-(s+2*p)+u) = s+p+(p-1-u) := by omega
  have c (u : Nat) (hu : u<p) : n-1-(n-(s+2*p)+p+u) = s+(p-1-u) := by omega
  rw [a i hi, a j hj, c i hi, c j hj]
  exact (g _ _ (by omega) (by omega)).symm

theorem Free.rev (g : Free w n) (b : Bound H n w) : Free (mirror H n w) n := by
  intro s p hp hl e
  apply g (n-(s+2*p)) p hp (by omega)
  intro i j hi hj
  have a := e (p-1-j) (p-1-i) (by omega) (by omega)
  rw [mirror_cmp b (by omega) (by omega), mirror_cmp b (by omega) (by omega)] at a
  have x (u : Nat) (hu : u<p) : n-1-(s+(p-1-u)) = n-(s+2*p)+p+u := by omega
  have y (u : Nat) (hu : u<p) : n-1-(s+p+(p-1-u)) = n-(s+2*p)+u := by omega
  rw [x i hi, x j hj, y i hi, y j hj] at a
  exact a.symm

theorem Extension.rev (g : Extension w q n r) (hr : r≤n) (h : Bound H n w)
    (b : Bound K (n+1) q) :
    Extension (mirror H n w) (mirror K (n+1) q) n (n-r) := by
  refine ⟨mirror_inj b g.1, ?_⟩
  intro i j hi hj
  have x (u : Nat) (hu : u<n) : shift (n-r) u < n+1 := by
    unfold shift
    split <;> omega
  have y (u : Nat) (hu : u<n) : n+1-1-shift (n-r) u = shift r (n-1-u) := by
    unfold shift
    split <;> split <;> omega
  change _ = cmp (mirror K (n+1) q) (shift (n-r) i) (shift (n-r) j)
  rw [mirror_cmp h hi hj, mirror_cmp b (x i hi) (x j hj), y i hi, y j hj]
  exact g.2 _ _ (by omega) (by omega)

theorem bounded (w : Seq) (n : Nat) : ∃ H, Bound H n w := by
  induction n with
  | zero => exact ⟨0,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨H,h⟩ := ih
    refine ⟨H+w n, ?_⟩
    intro i hi
    by_cases e : i=n
    · subst i; omega
    · have := h i (by omega)
      omega

end Super

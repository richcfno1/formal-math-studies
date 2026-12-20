import URT.Small.Drop

namespace URT.Small

namespace Config
variable {c : Config} {v : Bits} {i p r : Nat}

theorem capSmall (c : Config) (p : Nat) : c.cap p ≤ p/(c.k-2) := by
  unfold cap
  split <;> omega

theorem kernelFits (h : c.Algebra) (rpos : 0 < r)
    (e : c.g.n*p < (c.k-2)*(c.g.n*r+c.spare)) :
    c.cap (c.g.n*p)+1 ≤ c.g.n*r+(c.k-2) := by
  have a := h.dpos
  have := h.size
  have z : 0 < c.k-2 := by omega
  by_cases b : c.k-2 < c.spare
  · have t : c.g.n*p - (c.k-2)*c.spare < c.g.n*(c.k-2)*r := by
      rw [Nat.mul_add,Nat.mul_left_comm (c.k-2) c.g.n,← Nat.mul_assoc] at e
      have := Nat.mul_pos (Nat.mul_pos a z) rpos
      omega
    have d := indexLeft (Nat.mul_pos a z) _ t
    have l := Nat.mul_le_mul_left c.g.n (Nat.succ_le_of_lt d)
    rw [Nat.succ_eq_add_one] at l
    have m : c.cap (c.g.n*p) ≤ c.kernelCap (c.g.n*p) := by
      rw [cap,ite_eq_left (by simp [b])]
      exact Nat.min_le_right _ _
    apply Nat.le_trans (Nat.add_le_add_right m 1)
    unfold kernelCap
    omega
  have t := indexLeft z _ e
  have := c.capSmall (c.g.n*p)
  omega

theorem baseKernel (h : c.Algebra) (s : c.Direct v)
    (a : c.Kernel v i p r) (l : 0<r) (e : r<c.f.n) (j : 0<p) :
    (c.k-2)*(c.g.n*r+c.spare) ≤ c.g.n*p := by
  apply Nat.le_of_not_gt
  intro z
  have lim : c.g.n*p<c.limit := by
    apply Nat.lt_of_lt_of_le z
    apply Nat.mul_le_mul_left
    unfold height
    have := h.spareBounds
    have := Nat.mul_le_mul_left c.g.n (Nat.le_of_lt e)
    omega
  apply s (c.g.n*i) (c.g.n*p) (Nat.mul_pos h.dpos j) lim
  have m := (flows h v).visible a.1 (Rule.push h.gOK a.2)
  exact fun _ b => m _ (Nat.lt_of_lt_of_le b (kernelFits h l z))

theorem kernelSafe (h : c.Algebra) (z : c.Fixed v) (s : c.Direct v)
    (a : c.Kernel v i p r) (l : 0 < r) (j : 0 < p) :
    (c.k-2)*(c.g.n*r+c.spare) ≤ c.g.n*p := by
  induction p using Nat.strongRecOn generalizing i r with
  | ind p ih =>
    by_cases e : r < c.f.n
    · exact baseKernel h s a l e j
    obtain ⟨d,t⟩ := descend h z a (by omega)
    obtain ⟨jp,sp⟩ := shrinkPeriod h j d
    have m : 0 < r/c.f.n := (Nat.le_div_iff_mul_le h.fpos).mpr (by rw [Nat.one_mul]; omega)
    exact promote d (ih _ sp t m jp) (scaleDown h r)

theorem longForward (h : c.Algebra) (z : c.Fixed v) (s : c.Direct v)
    (b : Signals (c.T v) c.marker) (m : Fwd (c.Y v) i p r)
    (j : 0 < p) (l : c.height ≤ r) :
    (c.k-2)*r ≤ p := by
  unfold height at l
  obtain ⟨x,e,w⟩ := (flows h v).decode b m (by omega)
  have y : c.f.n ≤ (r-c.k)/c.g.n := (Nat.le_div_iff_mul_le h.dpos).mpr (by
    rw [Nat.mul_comm]; omega)
  have u : c.g.n ≤ r-c.k := by have := Nat.le_mul_of_pos_right c.g.n h.fpos; omega
  obtain ⟨d,a⟩ := firstDrop h e w u
  obtain ⟨g,t⟩ := descend h z a y
  have f : 0 < p/c.g.n := Nat.pos_of_ne_zero (fun k => by rw [k,Nat.mul_zero] at d; omega)
  have q := (shrinkPeriod h f g).1
  have n : 0 < (r-c.k)/c.g.n/c.f.n :=
    (Nat.le_div_iff_mul_le h.fpos).mpr (by rw [Nat.one_mul]; exact y)
  have k := kernelSafe h z s t n q
  exact Nat.le_trans (promote g k (originScale h r (by omega))) (Nat.le_of_eq d.symm)

theorem forward (h : c.Algebra) (z : c.Fixed v) (s : c.Direct v)
    (b : Signals (c.T v) c.marker) (m : Fwd (c.Y v) i p r)
    (j : 0 < p) : (c.k-2)*r ≤ p := by
  by_cases l : c.height ≤ r
  · exact longForward h z s b m j l
  apply Nat.le_of_not_gt
  intro e
  have t : p<c.limit := Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left _ (by omega))
  have u := indexLeft (show 0<c.k-2 by have := h.size; omega) _ e
  exact s i p j t (fun w a => m w (by have := c.capSmall p; omega))

end Config

end URT.Small

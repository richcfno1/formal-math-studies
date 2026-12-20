import Scale

namespace PrimeMap

variable {w k R d B n b t : ℕ}

/-- A witness is the beginning of a suffix in which to apply the interval bound. -/
def Credit (w k R d n : ℕ) : Prop := ∃ i ≤ n,
  L d * ((k+1)*n + A n + n + d*A i) ≤
  L d * (k*R*G w n + d*A n + i) + n

theorem initial_credit (w k R d : ℕ) : Credit w k R d 0 := by
  refine ⟨0,le_rfl,?_⟩
  simp [G,A,H,count_zero]

theorem Credit.bound (v : Credit w k R d n) (hd : 0 < d) :
    L d * ((k+1)*n + A n) ≤ L d * (k*R*G w n + M d) + n := by
  obtain ⟨i,hi,u⟩ := v
  have h : d*A n + i ≤ d*A i + n + M d := by
    have z : d*A n ≤ d*A i + (n-i) + M d := A_local hi hd
    omega
  linarith only [u,Nat.mul_le_mul_left (L d) h]

theorem Credit.good (v : Credit w k R d n) (hd : 0 < d)
    (lo : U d < n) (hi : n ≤ U (2*d)) : (k+1)*n ≤ k*R*G w n := by
  have z := v.bound hd
  rw [next] at hi
  have b : 2*n ≤ L d * A n := by
    have a := A_global ((eight hd).trans lo.le) hi
    unfold L
    linarith only [a]
  have a : L d * M d ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_right _ d)).trans
    ((total_error hd).trans lo.le)
  apply Nat.le_of_mul_le_mul_left _ (L_pos d)
  linarith only [a,b,z]

theorem Credit.small (v : Credit w k R d b) (e : Last b t)
    (a : (k+2)*t ≤ k*R*G w t + (k+2)*B)
    (u : (k+2)*B + k+3 ≤ d) : Credit w k R d (b+1+t) := by
  obtain ⟨i,hi,h⟩ := v
  refine ⟨i,by omega,?_⟩
  rw [e.inc]
  have p := Nat.mul_le_mul_left (L d) (Nat.mul_le_mul_left (k*R) (G_copy e w))
  linarith only [h,p,Nat.mul_le_mul_left (L d) a,Nat.mul_le_mul_left (L d) u,Nat.zero_le t]

theorem Credit.big (v : Credit w k R d b) (e : Last b t)
    (a : (k+1)*t ≤ k*R*G w t) (u : k+2 ≤ d) (r : U d < t) :
    Credit w k R d (b+1+t) := by
  have h := v.bound (by omega)
  refine ⟨b+1+t,le_rfl,?_⟩
  rw [e.inc]
  have p := Nat.mul_le_mul_left (L d) (Nat.mul_le_mul_left (k*R) (G_copy e w))
  have c := (total_error (d:=d) (by omega)).trans r.le
  linarith only [h,p,c,Nat.mul_le_mul_left (L d) a,Nat.mul_le_mul_left (L d) u]

theorem propagate (hk : 0 < k) (hd : d = D k B)
    (old : ∀ i, B ≤ i → i ≤ U d → (k+2)*i ≤ k*R*G w i)
    (hi : n ≤ U (2*d)) :
    Credit w k R d n ∧ (B ≤ n → (k+1)*n ≤ k*R*G w n) := by
  have u : (k+2)*B+k+3 ≤ d := hd ▸ D_size hk B
  have h : 0 < d := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have c : Credit w k R d n := by
      by_cases p : n = 0
      · subst n; exact initial_credit _ _ _ _
      obtain ⟨b,t,rfl,e⟩ := last_exists (Nat.pos_of_ne_zero p)
      have v := (ih b (by omega) (by omega)).1
      by_cases z : t ≤ U d
      · apply Credit.small v e _ u
        by_cases l : B ≤ t
        · exact (old t l z).trans (Nat.le_add_right _ _)
        exact le_trans (Nat.mul_le_mul_left _ (le_of_not_ge l)) (Nat.le_add_left _ _)
      have l : B ≤ t := by
        have : B ≤ (k+2)*B := Nat.le_mul_of_pos_left _ (by omega)
        have := upow d
        omega
      exact Credit.big v e ((ih t (by omega) (by omega)).2 l) (by omega) (by omega)
    refine ⟨c,fun l => ?_⟩
    rcases le_or_gt n (U d) with z|z
    · exact (Nat.mul_le_mul_right n (show k+1 ≤ k+2 by omega)).trans (old _ l z)
    exact c.good h z hi

end PrimeMap

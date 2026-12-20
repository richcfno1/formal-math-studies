import Safe
namespace Minimum
open List
variable {b m : ℕ} {l u r : Word}

theorem first_marker (b m : ℕ) : ∃ w, stack b m (b+1) = before b m 0 ++ [2] ++ w := by
  obtain ⟨v,e⟩ := nested (show 1≤b+1 by omega) b m
  rw [split,stack,nil_append] at e
  exact ⟨ramp m 0 3 ++ v,by rw [←e,append_assoc]⟩

theorem count_two (b m : ℕ) : (stack b m (b+1)).count 2=b+1 := by
  have h := total_count b m 2
  simp [base,tick,band] at h
  exact h

theorem omitted (d : Divisible (b+1) u) (e : l++u++r=stack b m (b+1))
    (h : 2 ∈ u) : 2∉l ∧ 2∉r := by
  have g := count_two b m
  rw [←e,count_append,count_append] at g
  have t := Nat.le_of_dvd (count_pos_iff.mpr h) (d 2)
  exact ⟨count_eq_zero.mp (by omega),count_eq_zero.mp (by omega)⟩

theorem outside (d : Divisible (b+1) u) (e : l++u++r=stack b m (b+1))
    (x : ℕ) (h : x<m+3) : b+1 ∣ l.count x+r.count x := by
  have t := total_count b m x
  rw [←e,count_append,count_append,show tick (m+3) x=0 by unfold tick;split <;> omega,
      Nat.add_zero] at t
  apply (Nat.dvd_add_iff_right (d x)).mpr
  rw [show u.count x+(l.count x+r.count x)=l.count x+u.count x+r.count x by omega,t]
  exact Nat.dvd_mul_right _ _

theorem no_head (hb : 3≤b) (d : Divisible (b+1) u) (e : l++u++r=stack b m (b+1))
    (h : 2 ∈ u) : l=[] := by
  obtain ⟨a,c⟩ := omitted d e h
  obtain ⟨w,f⟩ := first_marker b m
  have p : l <+: stack b m (b+1) := ⟨u++r,by rwa [←append_assoc]⟩
  have s : r <:+ stack b m (b+1) := ⟨l++u,e⟩
  have z := suffix_low s c
  have v := outside d e 1 (by omega)
  rw [z,Nat.add_zero] at v
  rw [f] at p
  have g := left_cut p a
  have t := (g.sublist.count_le 1).trans (before_count (by omega) m 1)
  have q : 1∉l := fun hx => (Nat.not_le_of_lt (Nat.lt_succ_of_le t))
    (Nat.le_of_dvd (count_pos_iff.mpr hx) v)
  obtain ⟨v',f'⟩ := before_start hb m 0
  rw [f'] at g
  exact prefix_nil g q

theorem no_tail {a d k : ℕ} (pk : 2≤k) (s : r <:+ ramp m d a)
    (h : ∀ x, x<a+m → k ∣ r.count x) : r=[] := by
  induction m generalizing a with
  | zero =>
    have := s.sublist.length_le
    simpa [ramp] using this
  | succ m ih =>
    rw [ramp] at s
    have t := s.sublist.count_le a
    rw [count_append,count_append,ramp_low (by omega)] at t
    simp [count_replicate] at t
    have q : a∉r := fun hx => (Nat.not_le_of_lt (show r.count a < k by omega))
      (Nat.le_of_dvd (count_pos_iff.mpr hx) (h a (by omega)))
    exact ih (right_cut s q) (fun x hx => h x (by omega))

theorem all_markers (hb : 3≤b) (d : Divisible (b+1) u)
    (e : l++u++r=stack b m (b+1)) (h : 2 ∈ u) : False := by
  have c := (omitted d e h).2
  have z := no_head hb d e h
  have s : r <:+ stack b m (b+1) := ⟨l++u,e⟩
  rw [split] at s
  have w := right_cut s c
  have q : r=[] := no_tail (k:=b+1) (by omega) w (by
    intro x hx
    have v := outside d e x (by omega)
    simpa [z] using v)
  have t := total_count b m (m+3)
  rw [←e,z,q,nil_append,append_nil,show tick (m+3) (m+3)=1 by simp [tick]] at t
  have v : b+1 ∣ 1 := (Nat.dvd_add_iff_right (d (m+3))).mpr
    (t.symm ▸ Nat.dvd_mul_right _ _)
  have := Nat.le_of_dvd (by decide) v
  omega

theorem stack_clear (hb : 3≤b) (m : ℕ) : Clear (b+1) (stack b m (b+1)) := by
  intro u g d
  by_cases h : 2 ∈ u
  · obtain ⟨l,r,e⟩ := g
    exact (all_markers hb d e h).elim
  · exact without_two hb le_rfl g d h
end Minimum

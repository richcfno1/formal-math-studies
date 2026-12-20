import Super.Zig

namespace Super

/-- 0 is the bottom level, 4 the top. Level 2 carries the recursive sequence. -/
def lev (i : Nat) : Nat :=
  if i%4=1 then 4 else if i%4=3 then 0 else if i%8=0 then 3 else
    if i%8=4 then 1 else 2

def weight (n : Nat) (v : Seq) (i : Nat) :=
  if i%4=2 then v (i/4) else n-1-i

def core (n : Nat) (v : Seq) (i : Nat) := lev i*n + weight n v i

def even (w : Seq) (i : Nat) := w (2*i)

variable {v : Seq} {n i j : Nat}

theorem lev_two (i : Nat) : lev i=2 ↔ i%4=2 := by
  unfold lev
  repeat' first | split | omega

theorem lev_max (i : Nat) : lev i≤4 := by
  unfold lev
  repeat' first | split | omega

theorem weight_lt (h : Perm v ((n+1)/4)) (hi : i<n) : weight n v i < n := by
  unfold weight
  split
  · have := h.2 (i/4) (by omega)
    omega
  · omega

theorem core_bound (h : Perm v ((n+1)/4)) (hi : i<n) : core n v i < 5*n := by
  have := Nat.mul_le_mul_right n (lev_max i)
  have := weight_lt h hi
  unfold core
  omega

theorem core_lt (h : Perm v ((n+1)/4)) (hi : i<n) (_hj : j<n) (e : lev i<lev j) :
    core n v i < core n v j := by
  have g := Nat.mul_le_mul_right n (show lev i+1 ≤ lev j by omega)
  rw [Nat.succ_mul] at g
  have := weight_lt h hi
  unfold core
  omega

theorem core_inj (h : Perm v ((n+1)/4)) : Distinct (core n v) n := by
  intro i j hi hj eq
  have e : lev i=lev j := by
    have a : ¬lev i<lev j := fun u => (Nat.ne_of_lt (core_lt h hi hj u)) eq
    have b : ¬lev j<lev i := fun u => (Nat.ne_of_lt (core_lt h hj hi u)) eq.symm
    omega
  unfold core at eq
  rw [e] at eq
  have u := Nat.add_left_cancel eq
  unfold weight at u
  have := lev_two i
  have := lev_two j
  split at u <;> split at u
  · have := h.1 (i/4) (j/4) (by omega) (by omega) u
    omega
  all_goals omega

theorem level_cmp (h : Perm v ((n+1)/4)) (hi : i<n) (hj : j<n)
    (e : lev i ≠ lev j) : cmp (core n v) i j = decide (lev i < lev j) := by
  by_cases a : lev i < lev j
  · simp [cmp,a,core_lt h hi hj a]
  · have b := core_lt h hj hi (by omega)
    simp [cmp,a,show ¬core n v i < core n v j by omega]

theorem lev_next (i : Nat) : lev i ≠ lev (i+1) ∧
    (lev i < lev (i+1) ↔ i%4=0 ∨ i%4=3) := by
  unfold lev
  repeat' first | split | omega

theorem lev_even (i : Nat) : lev (2*i) ≠ lev (2*(i+1)) ∧
    (lev (2*i) < lev (2*(i+1)) ↔ i%4=2 ∨ i%4=3) := by
  unfold lev
  repeat' first | split | omega

theorem core_zig (h : Perm v ((n+1)/4)) : Zig (core n v) n := by
  have slope (i : Nat) (hi : i+1<n) :
      up (core n v) i = decide (i%4=0 ∨ i%4=3) := by
    rw [up, level_cmp h (by omega) hi (lev_next i).1]
    simp only [(lev_next i).2]
  intro i hi
  rw [slope i (by omega), slope _ (by omega)]
  simp only [ne_eq, decide_eq_decide]
  omega

theorem even_zig (h : Perm v ((n+1)/4)) : Zig (even (core n v)) ((n+1)/2) := by
  have slope (i : Nat) (hi : i+1<(n+1)/2) :
      up (even (core n v)) i = decide (i%4=2 ∨ i%4=3) := by
    change cmp (core n v) (2*i) (2*(i+1)) = _
    rw [level_cmp h (by omega) (by omega) (lev_even i).1]
    simp only [(lev_even i).2]
  intro i hi
  rw [slope i (by omega), slope _ (by omega)]
  simp only [ne_eq, decide_eq_decide]
  omega

theorem core_free (h : Perm v ((n+1)/4)) (g : Free v ((n+1)/4)) : Free (core n v) n := by
  have f : Free (even (core n v)) ((n+1)/2) := by
    apply layer (even_zig h) g 1 (by omega) (by omega)
    intro a b _ _
    have ext (t : Nat) : even (core n v) (1+2*t) = 2*n + v t := by
      have m : (2*(1+2*t))%4=2 := by omega
      simp only [even,core,(lev_two _).mpr m,weight,m,ite_true,
        show 2*(1+2*t)/4=t by omega]
    simp [cmp,ext]
  apply layer (core_zig h) f 0 (by omega) (by omega)
  intros
  rw [Nat.zero_add, Nat.zero_add]; rfl

theorem supply (n : Nat) : ∃ w, Perm w n ∧ Free w n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨fun _ => 0,⟨by intro i j a; omega, by intro i a; omega⟩,by intro i p a b; omega⟩
    obtain ⟨v,h,g⟩ := ih ((n+1)/4) (by omega)
    exact ⟨_,norm_perm (core_inj h),(norm_same _ _).free (core_free h g)⟩

end Super

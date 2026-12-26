import Corners

/-!
When the largest disc starts on peg 0 and ends on peg 1, a shortest walk
uses either one or two moves of that disc. The lower bound retains an
explicit cost for every extra move.
-/

namespace DiskMetric

variable {l : List ℕ} {x y : State l} {a b c d i j k w : ℕ}

theorem direct_walk (w : ℕ) (l : List ℕ) (x y : State l) :
    Walk (w :: l) (0,x) (1,y) (direct w l x y) 1 := by
  obtain ⟨_,hx⟩ := to_corner l x 2
  obtain ⟨_,hy⟩ := to_corner l y 2
  have hs := switch w l (show (0 : Peg) ≠ 1 by decide)
  rw [show third 0 1 = 2 by decide] at hs
  exact concat (concat (lift_walk w 0 hx) hs) (lift_walk w 1 (reverse_walk hy))

theorem via_walk (w : ℕ) (l : List ℕ) (x y : State l) :
    Walk (w :: l) (0,x) (1,y) (via w l x y) 2 := by
  obtain ⟨_,hx⟩ := to_corner l x 1
  obtain ⟨_,hy⟩ := to_corner l y 0
  obtain ⟨_,ht⟩ := to_corner l (tower l 1) 0
  rw [tower_corner,ite_eq_right (by decide)] at ht
  have h₁ := switch w l (show (0 : Peg) ≠ 2 by decide)
  have h₂ := switch w l (show (2 : Peg) ≠ 1 by decide)
  rw [show third 0 2 = 1 by decide] at h₁
  rw [show third 2 1 = 0 by decide] at h₂
  rw [show via w l x y = corner l x 1 + w + cap l + w + corner l y 0 by unfold via; omega]
  exact concat (concat (concat (concat (lift_walk w 0 hx) h₁) (lift_walk w 2 ht)) h₂)
    (lift_walk w 1 (reverse_walk hy))

/-- The first largest-disc move reaches the destination. -/
theorem early_direct (h : Walk l x (tower l 2) a i)
    (hs : Walk (w :: l) (1,tower l 2) (1,y) b j) :
    direct w l x y + j*w ≤ a + w + b := by
  obtain ⟨d,k,hk,he⟩ := project_walk hs
  have h₁ := to_corner_lower h
  have h₂ : corner l y 2 ≤ d := from_corner_lower hk
  unfold direct
  omega

/-- The first move goes to peg 2 but the last is a direct 0-to-1 move.
Project the intervening walk onto the smaller discs. -/
theorem late_direct (h : Walk l x (tower l 1) a i)
    (hs : Walk (w :: l) (0,tower l 2) (2,tower l 1) b j)
    (ht : Walk l y (tower l 2) c k) :
    direct w l x y + (1+j)*w ≤ a + w + (c + w + b) := by
  obtain ⟨d,m,hm,he⟩ := project_walk hs
  have hm' : Walk l (tower l 2) (tower l 1) d m := hm
  have h₁ := to_corner_lower (concat h (reverse_walk hm'))
  have h₂ := to_corner_lower ht
  unfold direct
  rw [Nat.add_mul,one_mul]
  omega

/-- If first and last largest-disc moves both touch peg 2, the smaller
discs must make a full tower transfer between these moves. -/
theorem middle_via (h : Walk l x (tower l 1) a i)
    (hs : Walk (w :: l) (2,tower l 0) (2,tower l 1) b j)
    (ht : Walk l y (tower l 0) c k) :
    via w l x y + j*w ≤ a + w + (c + w + b) := by
  obtain ⟨d,m,hm,he⟩ := project_walk hs
  have hm' : Walk l (tower l 0) (tower l 1) d m := hm
  have hc := to_corner_lower hm'
  rw [tower_corner,ite_eq_right (by decide)] at hc
  have h₁ := to_corner_lower h
  have h₂ := to_corner_lower ht
  unfold via
  omega

/-- For every walk the number of largest-disc moves is the number in
one of the two constructions plus a nonnegative excess. -/
theorem path_bound (h : Walk (w :: l) (0,x) (1,y) c k) :
    (∃ j, k = 1+j ∧ direct w l x y + j*w ≤ c) ∨
    (∃ j, k = 2+j ∧ via w l x y + j*w ≤ c) := by
  obtain ⟨q,hq,a,b,i,j,hx,hb,hc,hk⟩ := first_exit h (show (0 : Peg) ≠ 1 by decide)
  change (0 : Peg) ≠ q at hq
  have hq' : q = 1 ∨ q = 2 := by fin_cases q <;> first | decide | contradiction
  rcases hq' with rfl | rfl
  · exact Or.inl ⟨j,hk,hc.symm ▸ early_direct hx hb⟩
  · obtain ⟨p,hp,u,v,s,t,hy,hm,he,hj⟩ := first_exit (reverse_walk hb) (show (1 : Peg) ≠ 2 by decide)
    change (1 : Peg) ≠ p at hp
    have hp' : p = 0 ∨ p = 2 := by fin_cases p <;> first | decide | contradiction
    rcases hp' with rfl | rfl
    · refine Or.inl ⟨1+t, by omega, ?_⟩
      rw [hc,he]
      exact late_direct hx hm hy
    · refine Or.inr ⟨t, by omega, ?_⟩
      rw [hc,he]
      exact middle_via hx hm hy

theorem distance_bound (h : Walk (w :: l) (0,x) (1,y) c k) :
    min (direct w l x y) (via w l x y) ≤ c := by
  rcases path_bound h with ⟨j,_,hj⟩ | ⟨j,_,hj⟩ <;> omega

/-- This distance formula holds even for zero costs. -/
theorem shortest_cost :
    (∃ k, Optimal (w :: l) (0,x) (1,y) c k) ↔ c = min (direct w l x y) (via w l x y) := by
  constructor
  · rintro ⟨k,h,hmin⟩
    exact le_antisymm (le_min (hmin _ _ (direct_walk ..)) (hmin _ _ (via_walk ..)))
      (distance_bound h)
  · intro h
    subst c
    rcases le_total (direct w l x y) (via w l x y) with he | he
    · exact ⟨1,by rw [min_eq_left he]; exact direct_walk ..,fun _ _ => distance_bound⟩
    · exact ⟨2,by rw [min_eq_right he]; exact via_walk ..,fun _ _ => distance_bound⟩

/-- Complete classification by optimal cost and largest-disc count.
Only the largest disc must have positive cost for this conclusion. -/
theorem optimal_iff (hw : 0 < w) :
    Optimal (w :: l) (0,x) (1,y) c k ↔
      (k = 1 ∧ c = direct w l x y ∧ direct w l x y ≤ via w l x y) ∨
      (k = 2 ∧ c = via w l x y ∧ via w l x y ≤ direct w l x y) := by
  constructor
  · intro h
    have hc := shortest_cost.mp ⟨k,h⟩
    rcases path_bound h.1 with ⟨j,hk,hj⟩ | ⟨j,hk,hj⟩
    · have hz : j = 0 := by
        by_contra hn
        have := Nat.mul_pos (Nat.pos_of_ne_zero hn) hw
        omega
      subst j
      left
      omega
    · have hz : j = 0 := by
        by_contra hn
        have := Nat.mul_pos (Nat.pos_of_ne_zero hn) hw
        omega
      subst j
      right
      omega
  · rintro (⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩)
    · exact ⟨direct_walk ..,fun _ _ H => (min_eq_left h).symm.trans_le (distance_bound H)⟩
    · exact ⟨via_walk ..,fun _ _ H => (min_eq_right h).symm.trans_le (distance_bound H)⟩

/-- Both optimal types occur precisely at an arithmetic tie. -/
theorem tie_iff (hw : 0 < w) (x y : State l) :
    direct w l x y = via w l x y ↔
      ∃ c, Optimal (w :: l) (0,x) (1,y) c 1 ∧ Optimal (w :: l) (0,x) (1,y) c 2 := by
  constructor
  · intro h
    exact ⟨_,(optimal_iff hw).mpr (Or.inl ⟨rfl,rfl,h.le⟩),
      (optimal_iff hw).mpr (Or.inr ⟨rfl,h,h.ge⟩)⟩
  · rintro ⟨c,h₁,h₂⟩
    rw [optimal_iff hw] at h₁ h₂
    omega

/-- Equal leading pegs can be stripped without altering the optimal cost.
A positive move cost forces the leading disc to stay fixed. -/
theorem common_peg (hw : 0 < w) (p : Peg) :
    Optimal (w :: l) (p,x) (p,y) c k ↔ k = 0 ∧ ∃ j, Optimal l x y c j := by
  constructor
  · rintro ⟨h,hmin⟩
    obtain ⟨a,i,ha,hc⟩ := project_walk h
    have ha' : Walk l x y a i := ha
    have hu := hmin _ _ (lift_walk w p ha')
    have hk : k = 0 := by
      by_contra hn
      have := Nat.mul_pos (Nat.pos_of_ne_zero hn) hw
      omega
    have he : c = a := by omega
    rw [he] at hmin ⊢
    exact ⟨hk,i,ha',fun _ _ hh => hmin _ _ (lift_walk w p hh)⟩
  · rintro ⟨rfl,j,h,hmin⟩
    refine ⟨lift_walk w p h,?_⟩
    intro d i hd
    obtain ⟨a,k,ha,he⟩ := project_walk hd
    have := hmin _ _ ha
    omega

/-- A two-disc tie with positive weights and different largest-disc counts. -/
theorem two_disc_tie :
    Optimal [1,1] (0,1,()) (1,0,()) 3 1 ∧ Optimal [1,1] (0,1,()) (1,0,()) 3 2 := by
  have h := fun (k : ℕ) => @optimal_iff [1] (1,()) (0,()) 3 k 1 (by decide)
  exact ⟨(h 1).mpr (by decide), (h 2).mpr (by decide)⟩

/-- Positivity of the largest cost is essential even on a single disc. -/
theorem zero_cost_exception : Optimal [0] (0,()) (1,()) 0 3 := by
  have h : Walk [0] (0,()) (1,()) 0 1 := direct_walk 0 [] () ()
  exact ⟨concat (concat h (reverse_walk h)) h, fun d _ _ => Nat.zero_le d⟩

end DiskMetric

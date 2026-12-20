import Counts
namespace Score
noncomputable section

/- Each down-step records how many up-steps have already occurred. -/
def up (w : W) := dn (flip w)
def draw (k : ℕ) : W → List ℕ
| [] => []
| true::w => draw (k+1) w
| false::w => k::draw k w

theorem up_len (w : W) : up w + dn w = w.length := by
  have q := measure (flip w)
  rw [flip_ht,flip_len] at q
  have p := measure w
  unfold up
  omega
theorem up_bal {w : W} (h : Bal w) : up w = dn w := by
  have := up_len w
  have := h.len
  omega

@[simp] theorem draw_len (w : W) (k : ℕ) : (draw k w).length = dn w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih => cases a <;> simp [draw,dn,ih]

theorem draw_range (w : W) (k : ℕ) (i : ℕ) (hi : i ∈ draw k w) :
    k ≤ i ∧ i ≤ k + up w := by
  induction w generalizing k with
  | nil => simp [draw] at hi
  | cons a w ih =>
    cases a
    · simp [draw] at hi
      rcases hi with rfl|hi
      · omega
      · exact ih _ hi
    · have p := ih (k+1) hi
      change k ≤ i ∧ i ≤ k + (up w + 1)
      omega

theorem draw_sorted (w : W) (k : ℕ) : (draw k w).Pairwise (· ≤ ·) := by
  induction w generalizing k with
  | nil => exact .nil
  | cons a w ih =>
    cases a
    · exact List.pairwise_cons.mpr ⟨fun i hi => (draw_range w k i hi).1,ih k⟩
    · exact ih (k+1)

theorem draw_inj {x y : W} {k : ℕ} (hl : x.length = y.length)
    (h : draw k x = draw k y) : x = y := by
  induction x generalizing y k with
  | nil => simp at hl; exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases a <;> cases b
      · exact congrArg (List.cons false) (ih hl (List.cons.inj h).2)
      · have p := (draw_range y (k+1) k (by rw [← show draw k (false::x)=draw (k+1) y from h]; simp [draw])).1
        omega
      · have p := (draw_range x (k+1) k (by rw [show draw (k+1) x=draw k (false::y) from h]; simp [draw])).1
        omega
      · exact congrArg (List.cons true) (ih hl (k:=k+1) h)

theorem draw_onto (s : List ℕ) (k m : ℕ) (hs : s.Pairwise (· ≤ ·))
    (p : ∀ i ∈ s, k ≤ i ∧ i ≤ k+m) : ∃ w, up w = m ∧ draw k w = s := by
  induction m generalizing s k with
  | zero =>
    induction s with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons i s ih =>
      have hi := p i (by simp)
      obtain ⟨w,hw,d⟩ := ih (List.pairwise_cons.mp hs).2 (fun j hj => p j (by simp [hj]))
      exact ⟨false::w,hw,by rw [draw,d,show i=k by omega]⟩
  | succ m ih =>
    induction s with
    | nil =>
      obtain ⟨w,hw,e⟩ := ih [] (k+1) .nil (by simp)
      exact ⟨true::w,congrArg Nat.succ hw,e⟩
    | cons i s inner =>
      by_cases h : k = i
      · obtain ⟨w,hw,d⟩ := inner (List.pairwise_cons.mp hs).2 (fun j hj => p j (by simp [hj]))
        exact ⟨false::w,hw,by rw [draw,d,h]⟩
      · have hi := p i (by simp)
        have q : ∀ j ∈ i::s, k+1 ≤ j ∧ j ≤ k+1+m := by
          intro j hj
          have v := p j hj
          rcases List.mem_cons.mp hj with rfl | hz
          · omega
          · have := (List.pairwise_cons.mp hs).1 j hz
            omega
        obtain ⟨w,hw,e⟩ := ih (i::s) (k+1) hs q
        exact ⟨true::w,congrArg Nat.succ hw,e⟩

theorem draw_add (x y : W) (k : ℕ) :
    draw k (x++y) = draw k x ++ draw (k+up x) y := by
  induction x generalizing k with
  | nil => simp [draw,up,flip,dn]
  | cons a x ih =>
    cases a
    · simp only [List.cons_append,draw,ih]
      rfl
    · simp only [List.cons_append,draw,ih]
      rw [show k+1+up x=k+up (true::x) by change k+1+up x=k+(up x+1);omega]

theorem draw_sum (w : W) (k : ℕ) :
    ((draw k w).sum:ℤ) = area w + (k:ℤ)*dn w + (dn w).choose 2 := by
  induction w generalizing k with
  | nil => simp [draw,area,dn]
  | cons a w ih =>
    cases a
    · rw [draw,List.sum_cons,Nat.cast_add,ih,area,dn,Nat.choose_succ_succ' (dn w) 1,
        Nat.choose_one_right]
      push_cast
      ring
    · rw [draw,ih,area,dn]
      push_cast
      ring

end
end Score

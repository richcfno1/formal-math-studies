import Witnesses

noncomputable section
namespace Up
open Polynomial Finset

variable {r d : ℕ} {x y : ℝ}

def Alone (r d : ℕ) := ∀ x : ℝ, value r d x = height r d ↔ x = r+d+1
def Pair (r d : ℕ) (u v : ℝ) := ∀ x : ℝ,
  value r d x = height r d ↔ x = u ∨ x = v ∨ x = r+d+1

theorem even_location (h : Even d) (e : value r d x = height r d) (t : x ≠ r+d+1) :
    0 < x ∧ x < r+1 ∧ hill r d x = height r d := by
  have u : x < r+1 := lt_of_not_ge (fun g => t (right_unique g e))
  rw [left_value,h.neg_pow,one_pow,one_mul] at e
  have p := height_pos r d
  refine ⟨?_,u,e⟩
  rw [← e,hill] at p
  exact pos_of_mul_pos_left p (prod_pos (fun i _ => factor u i)).le

theorem alone (h : Even d) (g : d = 0 ∨ r ≤ 1 ∨ (r = 2 ∧ d < 10)) : Alone r d := by
  intro x
  refine ⟨?_,fun t => t.symm ▸ at_top r d⟩
  intro e
  by_contra ne
  obtain ⟨p,u,a⟩ := even_location h e ne
  rcases g with rfl|b|⟨rfl,c⟩
  · simp [hill,height,Nat.factorial] at a
    linarith
  · exact (low b d p u).ne a
  by_cases t : d = 0
  · subst d
    norm_num [hill,height,Nat.factorial] at a
    norm_num at u
    linarith
  exact (small p (by simpa using u) d h (by omega) c).ne a

theorem two_known (h : Even d) (p : 0 < x) (b : x < y) (u : y < r+1)
    (a : hill r d x = height r d) (c : hill r d y = height r d) : Pair r d x y := by
  intro z
  constructor
  · intro e
    by_contra! l
    obtain ⟨m,n,f⟩ := even_location h e l.2.2
    rcases lt_or_gt_of_ne l.1 with i|i
    · exact no_three m i b u (f.trans a.symm) (c.trans a.symm)
    rcases lt_or_gt_of_ne l.2.1 with j|j
    · exact no_three p i j u (a.trans f.symm) (c.trans f.symm)
    exact no_three p b j n (a.trans c.symm) (f.trans c.symm)
  · rintro (rfl|rfl|rfl)
    · rw [left_value,h.neg_pow,one_pow,one_mul,a]
    · rw [left_value,h.neg_pow,one_pow,one_mul,c]
    exact at_top _ _

theorem two_cross {a b c : ℝ} (h : Even d) (p : 0 < a) (q : a ≤ b) (t : b < c)
    (w : c < r+1) (ha : height r d < hill r d a) (hb : height r d < hill r d b)
    (hc : hill r d c < height r d) :
    ∃ x y : ℝ, 0 < x ∧ x < a ∧ b < y ∧ y < c ∧ Pair r d x y := by
  obtain ⟨x,⟨u,i⟩,j⟩ := intermediate_value_Ioo p.le (continuous_hill r d).continuousOn
    (show height r d ∈ Set.Ioo (hill r d 0) (hill r d a) from
      ⟨by simpa [hill] using height_pos r d,ha⟩)
  obtain ⟨y,⟨l,m⟩,n⟩ := intermediate_value_Ioo' t.le (continuous_hill r d).continuousOn ⟨hc,hb⟩
  exact ⟨x,y,u,i,l,m,two_known h u ((i.trans_le q).trans l) (m.trans w) j n⟩

theorem threshold (h : Even d) (hd : 10 ≤ d) :
    ∃ x y : ℝ, 0 < x ∧ x < 1/2 ∧ 1/2 < y ∧ y < 1 ∧ Pair 2 d x y ∧
      Irrational x ∧ Irrational y := by
  have g := middle hd
  obtain ⟨x,y,a,b,c,e,f⟩ := two_cross h (by norm_num) le_rfl (show (1:ℝ)/2 < 1 by norm_num)
    (by norm_num) g g (first_edge d (by norm_num) (by norm_num) (by norm_num) le_rfl (by decide))
  refine ⟨x,y,a,b,c,e,f,?_,?_⟩
  · exact irrational_between (a := 0) ((f x).mpr (Or.inl rfl)) (by simpa using a)
      (by push_cast; linarith)
  exact irrational_between (a := 0) ((f y).mpr (Or.inr (Or.inl rfl)))
    (by push_cast; linarith) (by simpa using e)

theorem large (h : Even d) (hd : 2 ≤ d) (hr : 3 ≤ r) (g : ¬(r = 3 ∧ d = 2)) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ r-1 < y ∧ y < r ∧ Pair r d x y ∧
      Irrational x ∧ Irrational y := by
  have u : (3:ℝ) ≤ r := by exact_mod_cast hr
  have w (a : ℝ) (ha : a = 1 ∨ a = r-1) : height r d < hill r d a :=
    lt_of_le_of_ne (ridge hr hd a ha).1 (fun e => g ((ridge hr hd a ha).2 e))
  obtain ⟨x,y,a,b,c,e,f⟩ := two_cross h (by norm_num) (by linarith)
    (show (r:ℝ)-1 < r by linarith) (by linarith) (w 1 (Or.inl rfl))
    (w _ (Or.inr rfl)) (right_edge d (by linarith) (by linarith) le_rfl)
  refine ⟨x,y,a,b,c,e,f,?_,?_⟩
  · exact irrational_between (a := 0) ((f x).mpr (Or.inl rfl)) (by simpa using a)
      (by simpa using b)
  exact irrational_between (a := (r:ℤ)-1) ((f y).mpr (Or.inr (Or.inl rfl)))
    (by simpa using c) (by simpa using e)

theorem boundary : Pair 3 2 1 2 := by
  apply two_known (by decide) (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [hill,height,prod_range_succ,Nat.factorial]
end Up

import Priority

/-! A lottery may correlate both orientations with both positions. -/
noncomputable section
namespace Priority
open Finset

structure Lottery where
  ab : ℕ → ℕ → ℝ
  ba : ℕ → ℕ → ℝ
  hab : ∀ i j, 0 ≤ ab i j
  hba : ∀ i j, 0 ≤ ba i j

def tri (N : ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range N, ∑ i ∈ range (j+1), f i j

def size (L : Lottery) (N : ℕ) := tri N fun i j => L.ab i j + L.ba i j

def row (L : Lottery) (C : ℝ) (k p i j : ℕ) :=
  L.ab i j * (flag (i < k ∧ j < p) - C * flag (i < p)) +
  L.ba i j * (flag (i < p) - C * flag (j < k))

def test (L : Lottery) (N : ℕ) (C : ℝ) (k p : ℕ) :=
  tri N (row L C k p)

def Pass (L : Lottery) (N : ℕ) (C z : ℝ) :=
  ∀ k p, k ≤ N → p ≤ N+1 → k < p → test L N C k p ≤ z

variable {G : Type} [DecidableEq G] (L : Lottery) (N : ℕ) (C : ℝ) (D : Scene G)

def entry (u : G → ℝ) (i j : ℕ) :=
  L.ab i j * (pay u D.B (later D D.A i j) - C * pay u D.A (stock D i)) +
  L.ba i j * (pay u D.B (stock D i) - C * pay u D.A (later D D.B i j))

def envy (u : G → ℝ) := tri N (entry L C D u)

def Fair (z : ℝ) := ∀ {G : Type} [DecidableEq G] (D : Scene G) (u : G → ℝ),
  (∀ x, 0 ≤ u x ∧ u x ≤ 1) → Honest D.A u → envy L N C D u ≤ z

theorem tri_mono {f g : ℕ → ℕ → ℝ}
    (h : ∀ i j, i ≤ j → j < N → f i j ≤ g i j) :
    tri N f ≤ tri N g :=
  sum_le_sum fun _ hj => sum_le_sum fun _ hi =>
    h _ _ (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hj)

theorem tri_congr {f g : ℕ → ℕ → ℝ}
    (h : ∀ i j, i ≤ j → j < N → f i j = g i j) :
    tri N f = tri N g := le_antisymm
  (tri_mono N fun i j hi hj => (h i j hi hj).le)
  (tri_mono N fun i j hi hj => (h i j hi hj).ge)

theorem tri_add (f g : ℕ → ℕ → ℝ) :
    tri N (fun i j => f i j + g i j) = tri N f + tri N g := by
  simp only [tri,sum_add_distrib]

theorem tri_scale (a : ℝ) (f : ℕ → ℕ → ℝ) :
    tri N (fun i j => a * f i j) = a * tri N f := by simp only [tri,mul_sum]

theorem size_nn : 0 ≤ size L N := by
  unfold size tri
  exact sum_nonneg fun j _ => sum_nonneg fun i _ => add_nonneg (L.hab i j) (L.hba i j)

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  unfold flag
  split <;> split <;> first | exact le_rfl | exact zero_le_one | tauto

omit [DecidableEq G] in
theorem other_at_most (u : G → ℝ) (a : Ranking G) (S : Finset G) {P : Prop}
    (h : 0 < (demand u S).card → P) : pay (binary u) a S ≤ flag P := by
  rw [binary_pay]
  by_cases hp : P
  · rw [flag_yes hp]
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (pick_one a S)
  · rw [flag_no hp]
    have hh := card_le_card (sub_demand u (pick_mem a S))
    have he : (demand u (takeBest a S)).card = 0 := by
      have := mt h hp
      omega
    simp [he]

theorem entry_bound (u : G → ℝ) (hu : Honest D.A u) (hc : 0 ≤ C)
    {i j k p : ℕ} (hij : i ≤ j)
    (hi : (0 < (demand u (stock D i)).card ↔ i < p) ∧
      (1 < (demand u (stock D i)).card ↔ i < k))
    (hj : (0 < (demand u (stock D j)).card ↔ j < p) ∧
      (1 < (demand u (stock D j)).card ↔ j < k)) :
    entry L C D (binary u) i j ≤ row L C k p i j := by
  unfold entry row
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (L.hab _ _)
    rw [hits D u hu,hi.1]
    apply sub_le_sub_right
    apply other_at_most
    intro h
    have h₁ := card_le_card (sub_demand u (after_near D D.A hij).1)
    have h₂ := card_le_card (sub_demand u (after_subset D D.A i j))
    have h₃ := card_le_card (sub_demand u (rest_near D.A (stock D i)).1)
    have h₄ := rest_count D u hu (stock D i) (by omega)
    exact ⟨hi.2.mp (by omega),hj.1.mp (by omega)⟩
  · apply mul_le_mul_of_nonneg_left _ (L.hba _ _)
    rw [hits D u hu]
    apply sub_le_sub (other_at_most _ _ _ hi.1.mp)
    apply mul_le_mul_of_nonneg_left _ hc
    apply flag_mono
    intro h
    have := (near_demand u (after_near D D.B hij)).2
    have := hj.2.mpr h
    omega

theorem binary_bound (u : G → ℝ) (hu : Honest D.A u) (hc : 0 ≤ C)
    {z : ℝ} (hz : 0 ≤ z) (h : Pass L N C z) :
    envy L N C D (binary u) ≤ z := by
  obtain ⟨k,p,hk,hp,hkp,cut⟩ := cuts D u N
  apply le_trans (tri_mono N (f := entry L C D (binary u)) (g := row L C k p)
    fun i j hij hj => entry_bound L C D u hu hc hij (cut i (by omega)) (cut j hj))
  rcases hkp with hl|rfl
  · exact h _ _ hk hp hl
  have h0 : ∀ j < N, ¬ j < k := by
    intro j hj hj'
    have h' := (cut j hj).2.mpr hj'
    exact (Nat.not_lt_zero j) ((cut j hj).1.mp (by omega))
  have he : tri N (row L C k 0) = tri N (fun _ _ => 0) := by
    apply tri_congr
    intro i j hij hj
    simp [row,flag,h0 j hj]
  simpa [tri] using he.le.trans (show tri N (fun _ _ => 0) ≤ z by simp [tri,hz])


omit [DecidableEq G] in
theorem pay_scale (a : ℝ) (u v w : G → ℝ) (b : Ranking G) {S : Finset G}
    (hs : S ⊆ D.initial) (h : ∀ x ∈ D.initial, u x = a * v x + w x) :
    pay u b S = a * pay v b S + pay w b S := by
  rw [pay,pay,pay,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x hx => h x (hs (pick_mem _ _ hx))

theorem envy_scale (a : ℝ) (u v w : G → ℝ) (h : ∀ x ∈ D.initial, u x = a * v x + w x) :
    envy L N C D u = a * envy L N C D v + envy L N C D w := by
  unfold envy
  rw [← tri_scale,← tri_add]
  apply tri_congr
  intro i j hij _
  have hs : stock D i ⊆ D.initial := stock_nested D (Nat.zero_le i)
  have ht (b : Ranking G) : later D b i j ⊆ D.initial :=
    Subset.trans (after_near D b hij).1 (stock_nested D (Nat.zero_le j))
  unfold entry
  rw [pay_scale D a u v w _ (ht _) h,pay_scale D a u v w _ hs h,pay_scale D a u v w _ hs h,
    pay_scale D a u v w _ (ht _) h]
  ring

theorem envelope (hc : 0 ≤ C) {z : ℝ} (hz : 0 ≤ z) (h : Pass L N C z)
    (m : ℕ) (u : G → ℝ) (hu : Honest D.A u) (R : ℝ) (hr : 0 ≤ R)
    (hb : ∀ x ∈ D.initial, 0 ≤ u x ∧ u x ≤ R)
    (hm : (demand u D.initial).card ≤ m) : envy L N C D u ≤ R*z := by
  induction m generalizing u R
  all_goals
    by_cases he : ¬ (demand u D.initial).Nonempty
    · have hv : ∀ x ∈ D.initial, u x = 0 := by
        intro x hx
        apply le_antisymm _ (hb x hx).1
        exact le_of_not_gt fun h' => he ⟨x,mem_filter.mpr ⟨hx,h'⟩⟩
      rw [envy_scale L N C D 0 u (fun _ => 0) (fun _ => 0) (by simp;exact hv)]
      simpa [envy,tri,entry,pay] using mul_nonneg hr hz
    have hs := of_not_not he
    try exact False.elim ((not_lt_of_ge hm) (card_pos.mpr hs))
  rename_i m ih
  obtain ⟨x,hx,hmin⟩ := exists_min_image _ u hs
  obtain ⟨hxi,hxp⟩ := mem_filter.mp hx
  let v (y : G) := max 0 (u y - u x)
  have hv : Honest D.A v := by
    constructor
    · intro y hy
      apply hu.1
      unfold v at hy
      grind
    · intro y t ht
      apply hu.2
      unfold v at ht
      grind
  have hv' (y : G) (hy : y ∈ D.initial) : 0 ≤ v y ∧ v y ≤ R-u x := by
    have h₁ := (hb y hy).2
    have h₂ := (hb x hxi).2
    unfold v
    grind
  have hlt : demand v D.initial ⊂ demand u D.initial := by
    constructor
    · intro y hy
      obtain ⟨hy,hp⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,by unfold v at hp;grind⟩
    · exact fun h' => (show x ∉ demand v D.initial by simp [demand,v])
        (h' (mem_filter.mpr ⟨hxi,hxp⟩))
  have h' := card_lt_card hlt
  have heq : ∀ y ∈ D.initial, u y = u x * binary u y + v y := by
    intro y hy
    by_cases hp : 0 < u y
    · have hxy := hmin y (mem_filter.mpr ⟨hy,hp⟩)
      rw [binary,flag_yes hp,show v y = u y - u x from max_eq_right (sub_nonneg.mpr hxy)]
      ring
    · have h0 := le_antisymm (not_lt.mp hp) (hb y hy).1
      rw [binary,flag_no hp]
      unfold v
      grind
  have hr' := sub_nonneg.mpr (hb x hxi).2
  rw [envy_scale L N C D _ _ _ _ heq]
  linarith only [ih v hv _ hr' hv' (by omega),
    mul_le_mul_of_nonneg_left (binary_bound L N C D u hu hc hz h) hxp.le]

theorem sufficient (hc : 0 ≤ C) {z : ℝ} (hz : 0 ≤ z) (h : Pass L N C z) :
    Fair L N C z := by
  intro G _ D u hb hu
  simpa using envelope L N C D hc hz h _ u hu 1 zero_le_one (fun x _ => hb x) le_rfl

end Priority

import Coverage
noncomputable section
namespace Para
open Finset

def z (α : ℝ) (i : ℕ) := Int.fract (i*α)
def selector (α : ℝ) (i j : ℕ) : ℤ := ⌊z α i + z α j⌋
def link (α : ℝ) : Relation := fun i j => selector α i j = 0

theorem z_bounds (α : ℝ) (i : ℕ) : 0 ≤ z α i ∧ z α i < 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem link_iff (α : ℝ) (i j : ℕ) : link α i j ↔ z α i + z α j < 1 := by
  simp only [link,selector,Int.floor_eq_iff,Int.cast_zero,zero_add]
  exact and_iff_right (add_nonneg (z_bounds _ _).1 (z_bounds _ _).1)

theorem selector_binary (α : ℝ) (i j : ℕ) : selector α i j = 0 ∨ selector α i j = 1 := by
  by_cases h : z α i + z α j < 1
  · exact Or.inl ((link_iff α i j).2 h)
  · right
    rw [selector,Int.floor_eq_iff,Int.cast_one]
    exact ⟨le_of_not_gt h,add_lt_add (z_bounds _ _).2 (z_bounds _ _).2⟩

theorem small_shift (α ε : ℝ) (he : 0 < ε) :
    ∃ i j : ℕ, i < j ∧ z α i < z α j + ε ∧ z α j < z α i + ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have ha := (div_lt_iff₀ he).mp hN
  have hb : (0:ℝ) < N := (by positivity : (0:ℝ) < 1/ε).trans hN
  let f i := ⌊N*z α i⌋₊
  have hu (i : ℕ) : (f i:ℝ) ≤ N*z α i :=
    Nat.floor_le (mul_nonneg hb.le (z_bounds _ _).1)
  have hv (i : ℕ) : N*z α i < (f i:ℝ)+1 := Nat.lt_floor_add_one _
  have map : Set.MapsTo f ↑(range (N+1)) ↑(range N) := by
    intro i _
    have h : (f i:ℝ) < N := (hu i).trans_lt (mul_lt_of_lt_one_right hb (z_bounds _ _).2)
    exact mem_range.mpr (by exact_mod_cast h)
  obtain ⟨i,_,j,_,hne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : #(range N) < #(range (N+1))) map
  have ee := congrArg (Nat.cast (R:=ℝ)) e
  have g : z α i < z α j + ε := lt_of_mul_lt_mul_left
    (by linarith only [ee,ha,hv i,hu j] : N*z α i < N*(z α j+ε)) hb.le
  have f' : z α j < z α i + ε := lt_of_mul_lt_mul_left
    (by linarith only [ee,ha,hv j,hu i] : N*z α j < N*(z α i+ε)) hb.le
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,g,f'⟩
  · exact ⟨j,i,h,f',g⟩

theorem near_zero (α ε : ℝ) (he : 0 < ε) : ∃ u : ℕ, 0 < u ∧ z α u < ε := by
  let δ := min 1 ε
  have hd : 0 < δ := lt_min zero_lt_one he
  obtain ⟨i,j,hij,hi,hj⟩ := small_shift α δ hd
  let d := ⌊(j:ℝ)*α⌋-⌊(i:ℝ)*α⌋
  have e : ((j-i:ℕ):ℝ)*α = z α j - z α i + d := by
    rw [Nat.cast_sub hij.le]
    simp only [d,z,Int.fract,Int.cast_sub]
    ring
  by_cases h : z α i ≤ z α j
  · have q : z α j - z α i < δ := by linarith
    refine ⟨j-i,by omega,?_⟩
    rw [z,e,Int.fract_add_intCast,(Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h,q.trans_le
      (min_le_left ..)⟩)]
    exact q.trans_le (min_le_right ..)
  · let v := z α i-z α j
    have hv : 0 < v := by unfold v;linarith
    have hu : v < δ := by unfold v;linarith
    have hs := hu.trans_le (min_le_left ..)
    let k := ⌊1/v⌋₊
    have hl : (k:ℝ)*v ≤ 1 := (le_div_iff₀ hv).mp (Nat.floor_le (by positivity))
    have hr : 1 < ((k:ℝ)+1)*v := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one _)
    have hk : 0 < k := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0,Nat.cast_zero] at hr
      linarith)
    have eq : (↑(k*(j-i):ℕ):ℝ)*α = 1-k*v+↑((k:ℤ)*d-1) := by
      rw [Nat.cast_mul,mul_assoc,e]
      unfold v
      push_cast
      ring
    refine ⟨k*(j-i),Nat.mul_pos hk (by omega),?_⟩
    have hh : 1-(k:ℝ)*v < v := by linarith
    rw [z,eq,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hl,hh.trans hs⟩]
    exact hh.trans (hu.trans_le (min_le_right ..))

theorem low_after (α ε : ℝ) (he : 0 < ε) (B : ℕ) :
    ∃ u : ℕ, B < u ∧ z α u < ε := by
  obtain ⟨k,hk,g⟩ := near_zero (((B+1:ℕ):ℝ)*α) ε he
  refine ⟨k*(B+1),Nat.le_mul_of_pos_left _ hk,?_⟩
  rw [z,Nat.cast_mul,mul_assoc]
  exact g

theorem rotation_rich (α : ℝ) : Rich (link α) := by
  intro x k
  obtain ⟨u,h1,h2⟩ := low_after α _ (sub_pos.mpr (z_bounds α x).2) k
  exact ⟨u,h1,(link_iff ..).mpr (by linarith)⟩

theorem small_shield (α : ℝ) {u m : ℕ} (hu : 0 < u) (ha : z α u < 1-z α m) :
    Shield (link α) m u := by
  refine ⟨hu,(link_iff ..).mpr (by linarith),fun x y he => ?_⟩
  simp only [link_iff] at he ⊢
  by_cases hb : z α y + z α u < 1
  · exact Or.inl hb
  · exact Or.inr (Or.inr (by linarith))

theorem rotation_complete (α : ℝ) {r : ℕ → ℕ} (hr : Run (link α) r)
    (m : ℕ) (hm : 0 < m) : ∃ i, r i = m := by
  have h (B : ℕ) : ∃ u, B < u ∧ Shield (link α) m u := by
    obtain ⟨u,hb,hg⟩ := low_after α _ (sub_pos.mpr (z_bounds α m).2) B
    exact ⟨u,hb,small_shield α (by omega) hg⟩
  obtain ⟨M,hb,hu⟩ := unbounded_reserve hm h
  obtain ⟨i,_,e⟩ := hr.cover hm hb hu
  exact ⟨i,e⟩

end Para

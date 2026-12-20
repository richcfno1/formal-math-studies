import SquareRoot

namespace Center

def live (x : ℝ) := ∀ i, 0 < digit x i

theorem move (x : ℝ) (i j : ℕ) : digit (nextQ^[j] x) i = digit x (i+j) := by
  simp [digit,Function.iterate_add_apply]

theorem live_step {x : ℝ} (hx : live x) : live (nextQ x) :=
  fun i => hx (i+1)

theorem live_ge {x : ℝ} (hx : live x) : 1 ≤ x := by
  have h : 0 < ⌊x⌋ := hx 0
  exact le_trans (by exact_mod_cast (show 1 ≤ ⌊x⌋ by omega)) (Int.floor_le x)

theorem live_ne {x : ℝ} (hx : live x) : x ≠ (⌊x⌋:ℝ) := by
  intro h
  have he := live_ge (live_step hx)
  rw [nextQ,sub_eq_zero.mpr h] at he
  norm_num at he

theorem inv_step {x : ℝ} (hx : live x) : (x-⌊x⌋)*nextQ x=1 := by
  rw [nextQ,one_div,mul_inv_cancel₀ (sub_ne_zero.mpr (live_ne hx))]

theorem stretch {x : ℝ} (hx : live x) : 2 ≤ nextQ x * nextQ (nextQ x) := by
  have h : (1:ℝ) ≤ ⌊nextQ x⌋ := by
    exact_mod_cast (show 1 ≤ ⌊nextQ x⌋ from hx 1)
  nlinarith [inv_step (live_step hx), live_ge (live_step (live_step hx))]

theorem growth {x y : ℝ} (hx : live x) (hy : live y) (he : ⌊x⌋=⌊y⌋) :
    |nextQ x-nextQ y|=|x-y| *(nextQ x*nextQ y) := by
  have hh : nextQ x-nextQ y = -((x-y)*(nextQ x*nextQ y)) := by
    have hk := inv_step hx
    rw [he] at hk
    linear_combination nextQ y*hk - nextQ x*inv_step hy
  have hp : 0 ≤ nextQ x*nextQ y := mul_nonneg
    (by linarith [live_ge (live_step hx)]) (by linarith [live_ge (live_step hy)])
  rw [hh,abs_neg,abs_mul,abs_of_nonneg hp]

theorem double_growth {x y : ℝ} (hx : live x) (hy : live y)
    (he : digit x=digit y) :
    4*|x-y| ≤ |nextQ (nextQ x)-nextQ (nextQ y)| := by
  have h₀ : ⌊x⌋=⌊y⌋ := congrFun he 0
  have h₁ : ⌊nextQ x⌋=⌊nextQ y⌋ := congrFun he 1
  rw [growth (live_step hx) (live_step hy) h₁,growth hx hy h₀]
  have hm := mul_le_mul (stretch hx) (stretch hy) (by norm_num)
    (by linarith [stretch hx])
  nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (x-y))]

theorem bounded_gap (n : ℕ) {x y : ℝ} (hx : live x) (hy : live y)
    (he : digit x=digit y) : (n+1:ℝ)*|x-y|<1 := by
  induction n generalizing x y with
  | zero =>
    have h₀ : ⌊x⌋=⌊y⌋ := congrFun he 0
    norm_num
    have hu := Int.floor_le x
    have hv := Int.lt_floor_add_one x
    rw [h₀] at hu hv
    exact abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one y],by linarith [Int.floor_le y]⟩
  | succ n ih =>
    have he' : digit (nextQ (nextQ x))=digit (nextQ (nextQ y)) :=
      funext fun i => congrFun he (i+2)
    have hi := ih (live_step (live_step hx)) (live_step (live_step hy)) he'
    have hd := double_growth hx hy he
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n),abs_nonneg (x-y)]

theorem digits_injective {x y : ℝ} (hx : live x) (hy : live y)
    (he : digit x=digit y) : x=y := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr h))
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith [bounded_gap n hx hy he]

theorem loop_iff {x : ℝ} {w : List ℤ} (hw : good w) (hl : 0 < w.length) :
    path x w x ↔ (∀ i (hi : i < w.length), digit x i = w[i]) ∧
    ∀ i, digit x (i+w.length)=digit x i := by
  refine ⟨fun h => ⟨path_digit h,forever h⟩,?_⟩
  rintro ⟨he,hp⟩
  have hx : live x := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < w.length
      · rw [he i hi]
        exact hw _ (List.getElem_mem hi)
      have := ih (i-w.length) (by omega)
      rwa [← hp,Nat.sub_add_cancel (by omega)] at this
  have hq : digit (nextQ^[w.length] x)=digit x := funext fun i => (move x i _).trans (hp i)
  have hz : live (nextQ^[w.length] x) := by unfold live; rwa [hq]
  have hret := digits_injective hz hx hq
  suffices h : path x w (nextQ^[w.length] x) by rwa [hret] at h
  clear hret hz hq hp hw hl
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    have hf : ⌊x⌋=d := he 0 (by simp)
    rw [path,List.length_cons,Function.iterate_succ_apply]
    refine ⟨hf,by rw [← hf]; exact live_ne hx,ih ?_ (live_step hx)⟩
    intro i hi
    exact he (i+1) (by simpa using hi)

end Center

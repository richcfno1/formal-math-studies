import Signs

namespace StrictMajority

open Finset

variable {I : Type}

theorem split_size (F : Family I) (i : I) :
    (F.filter fun x => x i = true).card + (F.filter fun x => x i = false).card = F.card := by
  simpa only [Bool.not_eq_true] using
    card_filter_add_card_filter_not (s := F) (fun x => x i = true)

/-- A nonzero coordinate of frequency below one half gives a strict drop.
The larger slice can be used only when both input labels are false. -/
theorem single_decrease (F : Family I) (i : I)
    (hi : 0 < freq F i) (hm : 2 * freq F i < F.card) :
    Decrease F (fun x => x i) := by
  let A := slice F (fun x => x i)
  let a := (A true).card
  let b := (A false).card
  have hN : F.card = a + b := (split_size F i).symm
  have ha : 0 < a := hi
  have hlt : a < b := by
    change 2 * a < F.card at hm
    omega
  have hb := ha.trans hlt
  have har : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbr : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlog := Real.log_lt_log har (Nat.cast_lt.mpr hlt)
  let g : Bool → Bool → ℝ := fun x y =>
    if x ⊔ y = true then Real.log a else Real.log b
  refine ⟨?_, g, ?_, ?_⟩
  · intro l
    cases l
    · exact hb
    · exact ha
  · intro x y l hx hy
    change sizeLog (A l) ≤ g x y
    unfold g
    split
    · rename_i he
      have h := sup_le hx hy
      rw [he] at h
      rw [show l = true from top_unique h]
      exact le_rfl
    · cases l
      · exact le_rfl
      · exact hlog.le
  · change (∑ x, ∑ y, ((A x).card : ℝ) * (A y).card * g x y) <
      (F.card : ℝ) * ∑ x, ((A x).card : ℝ) * sizeLog (A x)
    rw [hN, Nat.cast_add]
    simp [g, sizeLog, show (A true).card = a from rfl,
      show (A false).card = b from rfl]
    apply sub_pos.mp
    convert mul_pos (mul_pos har hbr) (sub_pos.mpr hlog) using 1
    ring

/-- With two balanced coordinates, a smaller-than-independent intersection
gives counts a,b,b,a with a < b. A join equal to the top forces size a. -/
theorem pair_decrease (F : Family I) (i j : I)
    (hi : 2 * freq F i = F.card) (hj : 2 * freq F j = F.card)
    (hp : 0 < freq (F.filter fun x => x i = true) j)
    (hm : 4 * freq (F.filter fun x => x i = true) j < F.card) :
    Decrease F (fun x => (x i,x j)) := by
  let A := slice F (fun x => (x i, x j))
  let a := (A (true,true)).card
  let b := (A (true,false)).card
  have h11 : (A (true,true)).card = a := rfl
  have h10 : (A (true,false)).card = b := rfl
  have he : freq (F.filter fun x => x i = true) j = a := by
    simp only [a, A, slice, freq, filter_filter, Prod.mk.injEq]
  rw [he] at hp hm
  have hrow (v : Bool) : (A (v,true)).card + (A (v,false)).card =
      (F.filter fun x => x i = v).card := by
    simpa only [A, slice, filter_filter, Prod.mk.injEq] using
      split_size (F.filter fun x => x i = v) j
  have hcol : (A (true,true)).card + (A (false,true)).card = freq F j := by
    simpa only [A, slice, freq, filter_filter, Prod.mk.injEq, and_comm] using
      split_size (F.filter fun x => x j = true) i
  have htot : (A (true,true)).card + (A (true,false)).card +
      ((A (false,true)).card + (A (false,false)).card) = F.card := by
    rw [hrow true, hrow false, split_size]
  have hfirst : a + b = freq F i := hrow true
  have hN : F.card = 2 * (a + b) := by omega
  have h01 : (A (false,true)).card = b := by omega
  have h00 : (A (false,false)).card = a := by omega
  have hlt : a < b := by omega
  have hb := hp.trans hlt
  have har : 0 < (a : ℝ) := Nat.cast_pos.mpr hp
  have hlt' : (a : ℝ) < b := Nat.cast_lt.mpr hlt
  have hlog := Real.log_lt_log har hlt'
  let g : (Bool × Bool) → (Bool × Bool) → ℝ := fun x y =>
    if x ⊔ y = (true,true) then Real.log a else Real.log b
  refine ⟨?_, g, ?_, ?_⟩
  · intro l
    change 0 < (A l).card
    rcases l with ⟨x,y⟩
    cases x <;> cases y <;> simp only [h00, h01, h10, h11] <;> assumption
  · intro x y l hx hy
    change sizeLog (A l) ≤ g x y
    unfold g
    split
    · rename_i heq
      have h := sup_le hx hy
      rw [heq] at h
      rw [show l = (true,true) from top_unique h]
      exact le_rfl
    · rcases l with ⟨x',y'⟩
      cases x' <;> cases y' <;> simp only [sizeLog, h00, h01, h10, h11] <;>
        first | exact hlog.le | exact le_rfl
  · change (∑ x, ∑ y, ((A x).card : ℝ) * (A y).card * g x y) <
      (F.card : ℝ) * ∑ x, ((A x).card : ℝ) * sizeLog (A x)
    rw [hN, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
    have hfactor : 0 < 2 * (b : ℝ)^2 - (a : ℝ)^2 := by nlinarith
    simp [Fintype.sum_prod_type, g, sizeLog, h00, h01, h10, h11]
    apply sub_pos.mp
    convert mul_pos hfactor (sub_pos.mpr hlog) using 1
    ring

end StrictMajority

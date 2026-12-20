import Dynamics
namespace Sun
noncomputable section
namespace Poly

def conc (i : ℕ) : Bool :=
  let a := row i
  let b := row (i+1)
  let c := row (i+2)
  let d := row (i+3)
  lt (add (mul b (mul b c)) (mul d (mul a b))) (scale 2 (mul a (mul c c)))

def seed (i : ℕ) : Bool :=
  let a := row i
  let b := row (i+1)
  let c := row (i+2)
  let d := row (i+3)
  let z := [6,4]
  let k := (i+1)*(i+2)
  let j := k*(i+3)
  let s := mul z (add (mul a (mul c d)) (mul b (mul c c)))
  let t := scale 2 (mul z (mul b (mul b d)))
  le (scale 4 (mul z a)) (scale 5 b) &&
    le (mul b b) (mul a c) &&
    le (scale k (mul z (mul a c))) (add (scale k (mul z (mul b b))) (scale 4 (mul b c))) &&
    le t s &&
    le (scale j s) (add (scale j t) (scale 20 (mul b (mul c d))))

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem conc_ok (n : ℕ) (hn : 4 ≤ n) (hm : n ≤ 11) : conc n = true := by
  have a : (List.range 8).all (fun j => conc (j+4)) = true := by decide +kernel
  simpa [show n-4+4=n by omega] using
    (List.all_eq_true.mp a (n-4) (List.mem_range.mpr (by omega)))

theorem seed_ok (n : ℕ) (hn : 10 ≤ n) (hm : n ≤ 11) : seed n = true := by
  rcases (show n=10 ∨ n=11 by omega) with rfl | rfl <;> decide +kernel

theorem conc_base {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 4 ≤ n) (hm : n ≤ 11) :
    F x n + F x (n+2) < 2*F x (n+1) := by
  have h := val_lt (sub_nonneg.mpr hx) (conc_ok n hn hm)
  simp only [val_add,val_scale,val_mul,Nat.cast_ofNat] at h
  have r (i : ℕ) (a : 1 ≤ i) (b : i ≤ 14) : val (x-1) (row i) = R x i := by
    rw [← row_ok _ i a b,show 1+(x-1)=x by ring]
  rw [r n (by omega) (by omega),r (n+1) (by omega) (by omega),
      r (n+2) (by omega) (by omega),r (n+3) (by omega) (by omega)] at h
  have ha := R_pos hx n (by omega)
  have hb := R_pos hx (n+1) (by omega)
  have hc := R_pos hx (n+2) (by omega)
  have hz := zpos hx
  unfold F
  field_simp
  linear_combination h

theorem start {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n) (hm : n ≤ 11) :
    U x n ≤ 5/4 ∧ (0 ≤ D (U x) n ∧ D (U x) n ≤ 4) ∧
      (0 ≤ E (U x) n ∧ E (U x) n ≤ 20) := by
  have h := seed_ok n hn hm
  simp only [seed,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  have ht := sub_nonneg.mpr hx
  replace h1 := val_le ht h1
  replace h2 := val_le ht h2
  replace h3 := val_le ht h3
  replace h4 := val_le ht h4
  replace h5 := val_le ht h5
  have r (i : ℕ) (a : 1 ≤ i) (b : i ≤ 14) : val (x-1) (row i) = R x i := by
    rw [← row_ok _ i a b,show 1+(x-1)=x by ring]
  have z : val (x-1) [6,4] = Z x := by norm_num [val,Z]; ring
  simp only [val_add,val_scale,val_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul,z,
    r n (by omega) (by omega),r (n+1) (by omega) (by omega),r (n+2) (by omega) (by omega),
    r (n+3) (by omega) (by omega)] at h1 h2 h3 h4 h5
  have hb := R_pos hx (n+1) (by omega)
  have hc := R_pos hx (n+2) (by omega)
  have hd := R_pos hx (n+3) (by omega)
  have hz := zpos hx
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold U; field_simp; linear_combination h1
  · unfold D U
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    field_simp
    linear_combination h2
  · unfold D U; field_simp; linear_combination h3
  · unfold E U
    apply mul_nonneg (by positivity)
    field_simp
    linear_combination h4
  · unfold E U; field_simp; linear_combination h5

end Poly
end
end Sun

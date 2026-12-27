import Stability

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Bank
variable (R : Bank ι)

theorem drift {q : ι → ℝ} {y : ℝ} (hq : R.seated y q) (v : List ℝ) (i : ι) :
    |q i - R.run q v i| ≤ travel y v := by
  induction v generalizing q y with
  | nil => simp [travel_nil,nil]
  | cons a v ih =>
    have hh := R.nonexpansive (p := q) (q := q) (i := i)
      (by rw [sub_self,abs_zero]; exact abs_nonneg _) (le_refl |y-a|)
    rw [R.resting hq,abs_sub_comm y a] at hh
    rw [travel_cons,R.cons]
    exact (abs_sub_le _ _ _).trans (add_le_add hh (ih (R.seat q a)))

theorem shadow {p q : ι → ℝ} {x y d : ℝ} {w v : List ℝ} (i : ι)
    (h : Traces x w y v) (hq : R.seated y q) (hd : |p i - q i| ≤ d) :
    |R.run p w i - R.run q v i| + travel x w ≤ d + travel y v := by
  induction h generalizing p q d with
  | empty =>
    rw [R.nil,travel_nil,add_zero]
    exact (abs_sub_le _ _ _).trans (add_le_add hd (R.drift hq _ i))
  | @block x z zs y a u v he _ ih =>
    have hdiff : |z-a| + |z-x| ≤ |a-y| := by
      rcases he with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h₃),abs_of_pos (sub_pos.mpr h₂),
          abs_of_pos (sub_pos.mpr (show y < a by linarith))]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_neg (sub_neg.mpr h₂),
          abs_of_neg (sub_neg.mpr (show a < y by linarith))]
        linarith
    let e := |R.step p z i - R.run q (u ++ [a]) i|
    have hh := R.nonexpansive (x := z) (y := a)
      (hd.trans (le_add_of_nonneg_right (abs_nonneg (z-a))))
      (le_add_of_nonneg_left ((abs_nonneg _).trans hd))
    have he' : e + |z-x| ≤ d + travel y (u ++ [a]) := by
      unfold e
      linarith only [hdiff, hh, R.detour hq a u i,
        abs_nonneg (R.step q a i - R.run q (u ++ [a]) i),
        abs_sub_le (R.step p z i) (R.step q a i) (R.run q (u ++ [a]) i)]
    have hs : R.seated a (R.run q (u ++ [a])) := by
      rw [R.append]
      exact R.seat _ _
    have ht := ih (p := R.step p z) hs (show |R.step p z i - R.run q (u ++ [a]) i| ≤ e from le_rfl)
    rw [travel_cons,split_trip,R.cons,← List.singleton_append,← List.append_assoc,R.append]
    linarith only [he',ht]

namespace Tube
variable {R : Bank ι} (T : R.Tube) {p : ι → ℝ} {x : ℝ} {w v : List ℝ}

theorem error_bound (hp : R.regular p) (hx : R.seated x p) (hw : T.Program p w)
    (hv : T.done (R.run p v)) (i : ι) :
    |R.run p w i - R.run p v i| ≤ travel x v - travel x w := by
  have h := R.shadow i (T.compulsory hw hp hx hv) hx
    (show |p i - p i| ≤ 0 by simp)
  linarith only [h]

theorem rigid (hp : R.regular p) (hx : R.seated x p) (hw : T.Program p w)
    (hv : T.done (R.run p v)) (he : travel x v ≤ travel x w) :
    R.run p w = R.run p v := by
  ext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((T.error_bound hp hx hw hv i).trans (sub_nonpos.mpr he)))

end Tube
end Bank
end Memory

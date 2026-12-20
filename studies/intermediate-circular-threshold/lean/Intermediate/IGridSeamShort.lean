import Intermediate.IGridSeamCut
import Intermediate.IGridSeamTest
namespace IGrid.Local

variable {A m h g i j : Nat}

private theorem ordered {x y : Nat} (n k c : Nat) (hx : x<A) (hy : y<A) (hc : c≤1) :
    A*n+y ≤ A*k+c+x ↔
      n < k ∨ (n=k ∧ y≤c+x) ∨ (n=k+1 ∧ y=0 ∧ c=1 ∧ x+1=A) := by
  by_cases lt : n<k
  · have e := Nat.mul_le_mul_left A (show n+1≤k by omega)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
  by_cases eq : n=k
  · subst n; omega
  by_cases succ : n=k+1
  · subst n; rw [Nat.mul_add,Nat.mul_one]; omega
  have e := Nat.mul_le_mul_left A (show k+2≤n by omega)
  rw [Nat.mul_add,Nat.mul_two] at e
  omega

private theorem gap_order (gap : Gap A g) {x y : Nat}
    (hx : x<A) (hy : y<A) (kx : keep g x) (ky : keep g y) (nn : y ≠ g+6)
    (n k c : Nat) (hc : c≤1) :
    A*n+y ≤ A*k+c+x ↔
      (A-6)*n+drop6 g y ≤ (A-6)*k+c+drop6 g x := by
  obtain ⟨l,r,_,w⟩ := gap
  unfold keep at *
  have dx : drop6 g x < A-6 := by unfold drop6; split <;> omega
  have dy : drop6 g y < A-6 := by unfold drop6; split <;> omega
  rw [ordered _ _ _ hx hy hc,ordered _ _ _ dx dy hc]
  unfold drop6; split <;> split <;> omega

private theorem keep_index (gap : Gap A g)
    (px : avoid A g (column A i) (2*(42-i/A)+9)) (jv : j/A≤42) (py : avoid A g ((column A j+2*(j/A)+1)%A) (2*(j/A)+10))
    (n c : Nat) (hc : c≤1) :
    i + A*n + 1 ≤ 42*A+1+j+c ↔
    reindex A g i + (A-6)*n + 1 ≤ 42*(A-6)+1+reindex A g j+c := by
  have w := gap.width
  have hx : column A i<A := by unfold column; omega
  have hy : column A j<A := by unfold column; omega
  have kx := (protect_old gap (show 0≤3 by decide) px).keep
  have ky := (protect_new gap (show 0≤3 by decide) jv py).keep
  simp only [Nat.add_zero] at kx ky
  have nn : column A j ≠ g+6 := by
    unfold avoid at py
    by_cases z : column A j+2*(j/A)+1<A
    · rw [Nat.mod_eq_of_lt z] at py
      omega
    rw [Nat.mod_eq_sub_mod (by omega : A ≤ column A j+2*(j/A)+1),
        Nat.mod_eq_of_lt (by omega : column A j+2*(j/A)+1-A<A)] at py
    omega
  have ord := gap_order gap hx hy kx ky nn (i/A+n) (42+j/A) c hc
  simp only [Nat.mul_add,Nat.mul_comm A 42,Nat.mul_comm (A-6) 42] at ord
  have x := place_sum A i (by omega)
  have y := place_sum A j (by omega)
  have a := place_sum (A-6) (reindex A g i) (by omega)
  have b := place_sum (A-6) (reindex A g j) (by omega)
  rw [(place gap kx).1,(place gap kx).2] at a
  rw [(place gap ky).1,(place gap ky).2] at b
  omega

private theorem prior_bound (gap : Gap A g) (sh : Grid.Shape m A h)
    (px : avoid A g (column A i) (2*(42-i/A)+9)) (hi : i ≤ 42*A + seamLen m A) :
    reindex A g i ≤ 42*(A-6) + seamLen (m-1) (A-6) := by
  have w := gap.width
  have sl := seamLen_le m A
  have gu := gap.upper
  rw [same_len sh]
  have kx := (protect_old gap (show 0≤3 by decide) px).keep
  rw [Nat.add_zero] at kx
  have ⟨d,c⟩ := place gap kx
  by_cases a : i<42*A
  · have q := (Nat.div_lt_iff_lt_mul (show 0<A by omega)).mpr a
    rw [← d] at q
    have := (Nat.div_lt_iff_lt_mul (show 0<A-6 by omega)).mp q
    omega
  · have u : i/A=42 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e1 := place_sum A i (by omega)
    have e2 := place_sum (A-6) (reindex A g i) (by omega)
    rw [u,Nat.mul_comm] at e1
    rw [d,u,Nat.mul_comm,c] at e2
    unfold drop6 at e2; split at e2 <;> omega

private theorem after_bound (gap : Gap A g) {d : Nat}
    (jv : j/A≤42) (py : avoid A g ((column A j+2*(j/A)+1)%A) (2*(j/A)+10)) (hj : A ≤ j+1+d) :
    A-6 ≤ reindex A g j + 1 + d := by
  have w := gap.width
  have ky := (protect_new gap (show 0≤3 by decide) jv py).keep
  rw [Nat.add_zero] at ky
  have ⟨q,c⟩ := place gap ky
  by_cases a : A ≤ j
  · have d1 := (Nat.le_div_iff_mul_le (show 0<A by omega)).mpr
      (show 1*A ≤ j by omega)
    rw [← q] at d1
    have := (Nat.le_div_iff_mul_le (show 0<A-6 by omega)).mp d1
    omega
  · have u := Nat.div_eq_of_lt (show j<A by omega)
    have e1 := place_sum A j (by omega)
    have e2 := place_sum (A-6) (reindex A g j) (by omega)
    rw [u,Nat.mul_zero] at e1
    rw [q,u,Nat.mul_zero,c] at e2
    unfold drop6 at e2; split at e2 <;> omega


theorem shrink (sh : Grid.Shape m A h) (w : 134 ≤ A)
    (bad : Violation m A h) : Violation (m-1) (A-6) (h-3) := by
  obtain ⟨i,j,p,d,hi,hj,pos,hp,hd,lb,ub,eq⟩ := bad
  have sl := seamLen_le m A
  have pl : p < 42*A := Nat.lt_of_lt_of_le ub
    (by rw [Nat.mul_comm 42]; exact Nat.mul_le_mul_left _ (by omega))
  have jv : j/A ≤ 42 := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (show 0<A by omega)).mpr (by omega))
  have iv : i/A ≤ 42 := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (show 0<A by omega)).mpr (by omega))
  have dist : j/A ≤ i/A := by
    apply Classical.byContradiction
    intro gt
    have t := Nat.mul_le_mul_left A (show i/A+1 ≤ j/A by omega)
    rw [Nat.mul_add,Nat.mul_one] at t
    have := Nat.div_add_mod i A
    have := Nat.div_add_mod j A
    have := Nat.mod_lt i (show 0<A by omega)
    omega
  obtain ⟨g,gap,px,py⟩ := choose_gap w (column A i) ((column A j+2*(j/A)+1)%A)
    (2*(42-i/A)+9) (2*(j/A)+10) (by unfold column; omega) (Nat.mod_lt _ (by omega)) (by omega)
  have cp := (keep_index gap px jv py 0 0 (by decide)).mp (by omega)
  have cl := (keep_index gap px jv py d 1 (by decide)).mp (by omega)
  have cu := mt (keep_index gap px jv py (d+1) 1 (by decide)).mpr (by omega)
  rw [Nat.mul_zero] at cp
  refine ⟨reindex A g i,reindex A g j,42*(A-6)+1+reindex A g j-reindex A g i,d,
    prior_bound gap sh px hi, after_bound gap jv py hj, by omega, by omega,hd,by omega,by omega,?_⟩
  intro a ha _
  have h1 := reindex_add gap (i:=i) ha
    (fun c hc => (protect_old gap (show c≤3 by omega) px).keep)
  have h2 := reindex_add gap (i:=j) ha
    (fun c hc => (protect_new gap (show c≤3 by omega) jv py).keep)
  rw [← h1,← h2,prior_reindex gap sh (by omega) (protect_old gap ha px),
    after_reindex gap sh (by omega) (protect_new gap ha jv py),eq a ha (by assumption)]

theorem short128 (sh : Grid.Shape m A h) (ha : 128 ≤ A) : ¬ Violation m A h := by
  induction A using Nat.strongRecOn generalizing m h with
  | ind A ih =>
    by_cases small : A < 134
    · exact test_sound sh ha (test_base A ha small)
    intro bad
    exact ih (A-6) (by omega) (shrink_shape sh (by omega)) (by omega)
      (shrink sh (by omega) bad)

theorem short (sh : Grid.Shape m A h) (ha : 240 ≤ A) : ¬ Violation m A h :=
  short128 sh (by omega)

end IGrid.Local

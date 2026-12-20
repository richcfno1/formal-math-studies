import URT.Mask

namespace URT.Finite

theorem step_ok {n P w : Nat} (hp : n+1 < P) (limit : P ≤ 2^16*n)
    (dvd : n ∣ P) (ok : stepTest n P w = true) (t : Nat) (ht : t%n+1 < n) :
    w.testBit ((t+(n+1))%P) = w.testBit (t%P) := by
  have hi := Nat.mod_lt t (show 0 < P by omega)
  have he : (t%P)%n ≠ n-1 := by rw [Nat.mod_mod_of_dvd _ dvd]; omega
  have e := congrArg (fun x : Nat => x.testBit (t%P)) (beq_iff_eq.mp ok)
  simp only [Nat.testBit_or,delta_bit hi hp,lanes_bit (n-1) n 16 (t%P) (by omega),
    decide_eq_false he,Bool.or_false,Nat.mod_add_mod] at e
  revert e
  cases w.testBit (t%P) <;> cases w.testBit ((t+(n+1))%P) <;> decide

theorem different {n P w r : Nat} (lim : P ≤ 2^16*(n+1)) (dvd : n+1 ∣ P)
    (hp : n*(n+1)*r < P) (hr : 0 < r) (ok : oneTest n P w r = true) (t : Nat) :
    ∃ j, j < span n r ∧ (t+j)%(n+1) ≠ 0 ∧
      w.testBit ((t+j)%P) ≠ w.testBit ((t+j+n*(n+1)*r)%P) := by
  have hi := Nat.mod_lt t (show 0 < P by omega)
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  have len' := of_decide_eq_true len
  have e := congrArg (fun x : Nat => x.testBit (t%P)) (beq_iff_eq.mp all)
  simp only [Nat.testBit_and,low_bit,decide_eq_true hi,Bool.and_true] at e
  obtain ⟨j,b,hit⟩ := reaches e
  have pos : 0 < span n r := by unfold span; omega
  have hj : j < span n r := by omega
  rw [twice_bit _ P (t%P+j) (by omega), Nat.mod_add_mod] at hit
  have h := Nat.mod_lt (t+j) (show 0 < P by omega)
  simp only [differences, Nat.testBit_xor, Nat.testBit_and, delta_bit h hp, Nat.mod_add_mod,
    lanes_bit 0 (n+1) 16 ((t+j)%P) (by omega), Nat.mod_mod_of_dvd _ dvd] at hit
  refine ⟨j,hj,?_,?_⟩
  · intro ez
    simp [ez] at hit
  · intro ez
    simp [ez] at hit

theorem span_mono (n : Nat) {x y : Nat} (h : x ≤ y) : span n x ≤ span n y := by
  have := Nat.mul_le_mul_left (n+1) h
  unfold span
  omega

theorem reduce {R T : Nat} (t r : Nat) :
    (t+R*r)%(R*T) = (t+R*(r%T))%(R*T) := by
  have h := Nat.mod_add_div r T
  calc
    _ = (t+R*(r%T+T*(r/T)))%(R*T) := by rw [h]
    _ = _ := by rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.add_mul_mod_self_left]

def finite {n T w : Nat} (hn : 6 ≤ n) (ok : certify n T w = true) : Base n T := by
  let P := n*(n+1)*T
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hp,lim1,lim2⟩,step⟩,tests⟩ := ok
  refine ⟨fun i => w.testBit (i%P),step_ok hp lim1
    (Nat.dvd_trans (Nat.dvd_mul_right n _) (Nat.dvd_mul_right _ _)) step,?_⟩
  intro t r hr ne
  have hT : 0 < T := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at hp; omega)
  have modlt := Nat.mod_lt r hT
  have pos : 0 < r%T := Nat.pos_of_ne_zero (fun e => ne (Nat.dvd_of_mod_eq_zero e))
  have check := List.all_eq_true.mp tests (r%T) (List.mem_range.mpr modlt)
  simp only [show (r%T == 0) = false by simp [Nat.ne_of_gt pos],Bool.false_or] at check
  have dvd : n+1 ∣ P := Nat.dvd_trans (Nat.dvd_mul_left _ n) (Nat.dvd_mul_right _ _)
  have lt := Nat.mul_lt_mul_of_pos_left modlt
    (Nat.mul_pos (show 0 < n by omega) (show 0 < n+1 by omega))
  obtain ⟨j,hj,hj',e⟩ := different lim2 dvd lt pos check t
  refine ⟨j,Nat.lt_of_lt_of_le hj (span_mono n (Nat.mod_le r T)),hj',?_⟩
  unfold P
  rw [reduce (R:=n*(n+1)) (T:=T) (t+j) r]
  exact e

end URT.Finite

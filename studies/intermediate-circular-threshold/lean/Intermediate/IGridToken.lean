import Intermediate.IGridTokenSource
import Intermediate.IGridTokenCount

/-! A long excessive repetition would repeat a complete sequence of
tokens too close together. Only forward alignment of the anchors is used. -/
namespace IGrid

private theorem guard {marker k D z : Nat} {mask : Nat → Nat → Bool}
    (mark : ∀ k, mask k marker = decide ((k+1+2)%16 ≠ 0))
    (hz : 2 ≤ z)
    (eq : ∀ j, j < 8*z → mask (k+j) = mask (k+D+j)) : D = 8*(D/8) := by
  let j := 15-((k+2)%16)
  have e := congrFun (eq j (by omega)) marker
  rw [mark,mark] at e
  have h : (k+j+1+2)%16 = 0 := by omega
  simp [h] at e
  omega

theorem farToken {A h B F T L i p t marker : Nat} {batch : Nat → Nat}
    {mask : Nat → Nat → Bool} {w : Nat → Fin (4*A+2)}
    (ha : 26 ≤ A) (hh : 14 ≤ h) (hb : B = A*h) (hf : F ≤ A+1) (_ht : 0 < T)
    (zero : batch 0 = 0)
    (step : ∀ k, batch k+B ≤ batch (k+1) ∧ batch (k+1) ≤ batch k+B+1)
    (per : ∀ k, batch (k+8*T) = batch k + L)
    (mark : ∀ k, mask k marker = decide ((k+1+2)%16 ≠ 0))
    (recover : ∀ a b, (∀ j, j < 8 → mask (8*a+j) = mask (8*b+j)) → w a = w b)
    (safe : ∀ i d z, 0 < d → d < T →
      (∀ j, j < z → w (i+j) = w (i+d+j)) → 2*A*z ≤ d)
    (align : ∀ k, i+2*A ≤ anchor batch B F k → anchor batch B F k+3*A < i+t →
      ∃ l, anchor batch B F k+p = anchor batch B F l ∧ mask k = mask l)
    (hp : p < L) (far : 64*A*B ≤ p) (big : p < A*t) : False := by
  have hA : 14*A ≤ B := by rw [hb,Nat.mul_comm 14]; exact Nat.mul_le_mul_left A hh
  have hB : 16 ≤ B := by omega
  have ht : 64*B < t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [← Nat.mul_assoc,Nat.mul_comm A 64]
    exact Nat.lt_of_le_of_lt far big
  have ppos : 0 < p := by
    have : 0 < 64*A*B := Nat.mul_pos (by omega) (by omega)
    omega
  let f := anchor batch B F
  have gap : Count.Gap B f := by
    intro k
    have := step k
    unfold f anchor
    omega
  have init : f 0 ≤ B := by simp [f,anchor,zero]
  have period (k : Nat) : f (k+8*T) = f k+L := by
    unfold f anchor
    rw [per]
    omega
  obtain ⟨z,hz,hsize,fit⟩ := Count.count (A:=A) hB (by omega) ht
  obtain ⟨a,window⟩ := Count.window (i:=i) gap (by omega) init fit
  let k := 8*a
  have hit (j : Nat) (hj : j < 8*z) : ∃ l, f (k+j)+p = f l ∧ mask (k+j) = mask l :=
    align _ (window j hj).1 (window j hj).2
  obtain ⟨l,el,_⟩ := hit 0 (by omega)
  rw [Nat.add_zero] at el
  have lo : k < l := by
    by_cases e : l ≤ k
    · have := Count.mono gap e
      omega
    omega
  have hi : l < k+8*T := by
    by_cases e : k+8*T ≤ l
    · have := Count.mono gap e
      rw [period] at this
      omega
    omega
  let D := l-k
  have ek : f k+p = f (k+D) := by rw [show k+D=l by omega];exact el
  have dist := Count.growth gap k D
  have masks (j : Nat) (hj : j < 8*z) : mask (k+j) = mask (k+D+j) :=
    (Count.translate gap (by omega) ek hit j hj).2
  have div := guard mark hz masks
  have matched (r : Nat) (hr : r < z) : w (a+r) = w (a+D/8+r) := by
    apply recover
    intro j hj
    have e := masks (8*r+j) (by omega)
    rw [show 8*(a+r)+j = k+(8*r+j) by omega,
        show 8*(a+D/8+r)+j = k+D+(8*r+j) by omega]
    exact e
  have source := safe a (D/8) z (by omega) (by omega) matched
  have lower : 16*A*z ≤ D := by
    have x := Nat.mul_le_mul_left 8 source
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at x
    exact Nat.le_trans x (Nat.le_of_eq div.symm)
  have cmp := Nat.mul_le_mul_right B lower
  have small := Nat.mul_lt_mul_of_pos_left hsize (by omega : 0 < A)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm A 16] at small
  omega

end IGrid

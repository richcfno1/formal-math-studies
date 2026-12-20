import Intermediate.IGridToken
import Intermediate.IGridTokenRead
import Intermediate.IGridMiniCircuit

/-! Sixteen batches per token. The window estimate keeps the final
single-batch saving explicitly, even at t just above 64B. -/
namespace IGrid
namespace MiniFar

theorem count {A B t : Nat} (hb : 64+5*A ≤ B) (ht : 50*B < t) :
    ∃ z : Nat, 1 ≤ z ∧ t < 32*z*B ∧ (16*z+15)*(B+1)+5*A ≤ t := by
  let k := t/(32*B)
  have pos : 0 < 32*B := by omega
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have lo : k*(32*B) ≤ t := Nat.div_mul_le_self _ _
  have hi : t < (k+1)*(32*B) :=
    (Nat.div_lt_iff_lt_mul pos).mp (show k < k+1 by omega)
  rw [Nat.mul_left_comm k] at lo
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hi
  refine ⟨k+1,by omega,hi,?_⟩
  by_cases one : k=1
  · rw [one];omega
  have fk := Nat.mul_le_mul_right (B-1) (show 2 ≤ k by omega)
  rw [Nat.mul_sub k,Nat.mul_one] at fk
  rw [show 16*(k+1)+15 = 16*k+31 by omega,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc]
  omega

theorem window {f : Nat → Nat} {A B i t z : Nat} (step : Count.Gap B f)
    (hb : 2 ≤ B) (init : f 0 ≤ B) (fit : (16*z+15)*(B+1)+5*A ≤ t) :
    ∃ a, ∀ j, j < 16*z → i+2*A ≤ f (16*a+j) ∧ f (16*a+j)+3*A < i+t := by
  obtain ⟨k,lo,hi⟩ := Count.locate step hb init (i+2*A)
  let a := (k+15)/16
  refine ⟨a,?_⟩
  intro j hj
  have e := Count.growth step k (16*a+j-k)
  rw [Nat.add_sub_of_le (by omega : k ≤ 16*a+j)] at e
  have mul := Nat.mul_le_mul_right (B+1) (show 16*a+j-k ≤ 16*z+14 by omega)
  rw [show 16*z+15 = (16*z+14)+1 by omega,Nat.succ_mul] at fit
  omega
private theorem guard {marker k D z : Nat} {mask : Nat → Nat → Bool}
    (mark : ∀ k, mask k marker = decide ((k+1+2)%16 ≠ 0))
    (hz : 1 ≤ z)
    (eq : ∀ j, j < 16*z → mask (k+j) = mask (k+D+j)) : D = 16*(D/16) := by
  let j := 15-((k+2)%16)
  have e := congrFun (eq j (by omega)) marker
  rw [mark,mark] at e
  have h : (k+j+1+2)%16 = 0 := by omega
  simp [h] at e
  omega

end MiniFar

theorem mini_far {A h B F T L i p t marker : Nat} {batch : Nat → Nat}
    {mask : Nat → Nat → Bool} {w : Nat → Fin (4*A+2)}
    (ha : 50 ≤ A) (hh : 14 ≤ h) (hb : B = A*h) (hf : F ≤ A+1) (_ht : 0 < T)
    (zero : batch 0 = 0)
    (step : ∀ k, batch k+B ≤ batch (k+1) ∧ batch (k+1) ≤ batch k+B+1)
    (per : ∀ k, batch (k+16*T) = batch k + L)
    (mark : ∀ k, mask k marker = decide ((k+1+2)%16 ≠ 0))
    (recover : ∀ a b, (∀ j, j < 16 → mask (16*a+j) = mask (16*b+j)) → w a = w b)
    (safe : ∀ i d z, 0 < d → d < T →
      (∀ j, j < z → w (i+j) = w (i+d+j)) → 2*A*z ≤ d)
    (align : ∀ k, i+2*A ≤ anchor batch B F k → anchor batch B F k+3*A < i+t →
      ∃ l, anchor batch B F k+p = anchor batch B F l ∧ mask k = mask l)
    (hp : p < L) (far : 50*A*B ≤ p) (big : p < A*t) : False := by
  have hA : 14*A ≤ B := by rw [hb,Nat.mul_comm 14]; exact Nat.mul_le_mul_left A hh
  have hB : 16 ≤ B := by omega
  have ht : 50*B < t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [← Nat.mul_assoc,Nat.mul_comm A 50]
    exact Nat.lt_of_le_of_lt far big
  have ppos : 0 < p := by
    have : 0 < 50*A*B := Nat.mul_pos (by omega) (by omega)
    omega
  let f := anchor batch B F
  have gap : Count.Gap B f := by
    intro k
    have := step k
    unfold f anchor
    omega
  have init : f 0 ≤ B := by simp [f,anchor,zero]
  have period (k : Nat) : f (k+16*T) = f k+L := by
    unfold f anchor
    rw [per]
    omega
  obtain ⟨z,hz,hsize,fit⟩ := MiniFar.count (A:=A) (by omega) ht
  obtain ⟨a,window⟩ := MiniFar.window (i:=i) gap (by omega) init fit
  let k := 16*a
  have hit (j : Nat) (hj : j < 16*z) : ∃ l, f (k+j)+p = f l ∧ mask (k+j) = mask l :=
    align _ (window j hj).1 (window j hj).2
  obtain ⟨l,el,_⟩ := hit 0 (by omega)
  rw [Nat.add_zero] at el
  have lo : k < l := by
    by_cases e : l ≤ k
    · have := Count.mono gap e
      omega
    omega
  have hi : l < k+16*T := by
    by_cases e : k+16*T ≤ l
    · have := Count.mono gap e
      rw [period] at this
      omega
    omega
  let D := l-k
  have ek : f k+p = f (k+D) := by rw [show k+D=l by omega];exact el
  have dist := Count.growth gap k D
  have masks (j : Nat) (hj : j < 16*z) : mask (k+j) = mask (k+D+j) :=
    (Count.translate gap (by omega) ek hit j hj).2
  have div := MiniFar.guard mark hz masks
  have matched (r : Nat) (hr : r < z) : w (a+r) = w (a+D/16+r) := by
    apply recover
    intro j hj
    have e := masks (16*r+j) (by omega)
    rw [show 16*(a+r)+j = k+(16*r+j) by omega,
        show 16*(a+D/16+r)+j = k+D+(16*r+j) by omega]
    exact e
  have source := safe a (D/16) z (by omega) (by omega) matched
  have lower : 32*A*z ≤ D := by
    have x := Nat.mul_le_mul_left 16 source
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at x
    exact Nat.le_trans x (Nat.le_of_eq div.symm)
  have cmp := Nat.mul_le_mul_right B lower
  have small := Nat.mul_lt_mul_of_pos_left hsize (by omega : 0 < A)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm A 32] at small
  omega

end IGrid

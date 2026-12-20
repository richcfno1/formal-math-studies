import Intermediate.IGridMiniSeamCheck

namespace IGrid.SeamMini
open Local

def localLabel (A h : Nat) (f : Nat → Nat) (v : Nat) :=
  f (slot A h (v/A) (A-1-v%A))

def oldTwo (m A h B i : Nat) :=
  if i<B then localLabel A h (early m A) i
  else if i<2*B then localLabel A h (unspin m) (i-B)
  else A-1-(i-2*B)

def newTwo (m A h B j : Nat) :=
  if j<B then localLabel A h (seamPerm m A) j
  else localLabel A h (fun z => seamPerm m A (spin m z)) (j-B)

def Violation (m A h B : Nat) : Prop :=
  ∃ i j p d : Nat, i ≤ 2*B + seamLen m A ∧
    A ≤ j+1+d ∧ i+p = 2*B+1+j ∧ 0 < p ∧ d ≤ 45 ∧
    A*d ≤ p ∧ p < A*(d+1) ∧
    (∀ a, a ≤ 4 → a ≤ d → oldTwo m A h B (i+a) = newTwo m A h B (j+a))

private theorem figure_bit {m A h B : Nat} (sh : Grid.Shape m A h) (hb : B=A*h)
    (f : Nat → Nat) (b i : Nat) :
    (figure A h f b).testBit i = (decide (i<B) && (localLabel A h f i).testBit b) := by
  have := sh.low
  have := sh.left
  have ap : 0<A := by omega
  have raw : Grid.slot h (i/A) (A-1-i%A) < 2*h := by
    unfold Grid.slot
    split
    · omega
    · exact Nat.mod_lt _ (by omega)
  have e : i/A<h ↔ i<B := by
    rw [Nat.div_lt_iff_lt_mul ap,hb,Nat.mul_comm]
  unfold figure
  rw [rows_bit A h 0 i _ (by omega) ap h (by omega)]
  simp [e,localLabel,slot,
    show 2*h-1-(2*h-1-Grid.slot h (i/A) (A-1-i%A))=Grid.slot h (i/A) (A-1-i%A) by omega]

private theorem first_bit {m A h B : Nat} (sh : Grid.Shape m A h) (hb : B=A*h)
    (b i : Nat) (hi : i<2*B+A) :
    (charts A b).1.testBit i = (oldTwo m A h B i).testBit b := by
  have := sh.low
  have := sh.high
  have := sh.left
  have := sh.right
  unfold charts
  simp only [show (A+1)/2+1=h by omega,show (A-2)/6=m by omega, ←hb]
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,paint_bit,figure_bit sh hb]
  unfold oldTwo
  by_cases lt : i<B
  · simp [lt,show ¬i≥B by omega,show ¬i≥2*B by omega]
  by_cases lt2 : i<2*B
  · simp [lt,lt2,show i≥B by omega,show ¬i≥2*B by omega,show i-B<B by omega]
  simp [lt,lt2,show i≥2*B by omega,show ¬ i-B<B by omega,show i-2*B<A by omega]

private theorem second_bit {m A h B : Nat} (sh : Grid.Shape m A h) (hb : B=A*h)
    (b j : Nat) (hj : j<2*B) :
    (charts A b).2.testBit (2*B+1+j) = (newTwo m A h B j).testBit b := by
  have := sh.low
  have := sh.high
  have := sh.left
  have := sh.right
  unfold charts
  simp only [show (A+1)/2+1=h by omega,show (A-2)/6=m by omega, ←hb]
  simp only [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,Nat.testBit_or,figure_bit sh hb,
    show 2*B+1+j≥2*B+1 by omega,decide_true,Bool.true_and]
  unfold newTwo
  by_cases lt : j<B
  · simp [lt,show ¬j≥B by omega]
  simp [lt,show j≥B by omega,show j-B<B by omega]

private theorem diff_false (i p : Nat) (ps : List (Nat × Nat))
    (eq : ∀ z ∈ ps, z.1.testBit i = z.2.testBit (i+p)) :
    (diff p ps).testBit i = false := by
  induction ps with
  | nil => simp [diff]
  | cons z ps ih =>
    have ez := eq z (by simp)
    rw [diff,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.add_comm p i,← ez,ih (fun a ha => eq _ (by simp [ha]))]
    simp

theorem check_sound {m A h B : Nat} (sh : Grid.Shape m A h) (hb : B=A*h) (ha : 50≤A)
    (ok : check A = true) : ¬ Violation m A h B := by
  rintro ⟨i,j,p,d,hi,hj,pos,hp,hd,lb,ub,eq⟩
  have ap : 0 < A := by omega
  have dv : p/A=d := Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
  have pl : p < 46*A := (Nat.div_lt_iff_lt_mul ap).mp (by omega)
  have lowD := seamLen_le m A
  have := sh.low
  have := sh.high
  have := sh.left
  have := sh.right
  have bl : 26*A ≤ B := by
    rw [hb, Nat.mul_comm A]
    exact Nat.mul_le_mul_right _ (by omega)
  let ps := (List.range 8).map (charts A)
  have bb (a : Nat) (a1 : a≤4) (a2 : a≤d) :
      (diff p ps).testBit (i+a) = false := by
    apply diff_false
    intro z hz
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
    rw [first_bit sh hb _ _ (by omega),show i+a+p=2*B+1+(j+a) by omega,
      second_bit sh hb _ _ (by omega),eq a a1 a2]
  have mask :
      let b := diff p ps
      let c := b ||| (b >>> (min 1 d))
      let s := c ||| (c >>> (min 2 (d-1)))
      (s ||| (s >>> (min 1 (d-3)))).testBit i = false := by
    simp only [Nat.testBit_or,Nat.testBit_shiftRight]
    have b0 := bb 0 (by omega) (by omega)
    rw [Nat.add_zero] at b0
    rw [b0,show min 1 d+i=i+min 1 d by omega,
      bb _ (by omega) (by omega),show min 2 (d-1)+i=i+min 2 (d-1) by omega,
      bb _ (by omega) (by omega),
      show min 1 d+(i+min 2 (d-1)) = i+(min 1 d+min 2 (d-1)) by omega,
      bb _ (by omega) (by omega),show min 1 (d-3)+i=i+min 1 (d-3) by omega,
      bb _ (by omega) (by omega),
      show min 1 d+(i+min 1 (d-3)) = i+(min 1 d+min 1 (d-3)) by omega,
      bb _ (by omega) (by omega),
      show min 2 (d-1)+(i+min 1 (d-3)) = i+(min 2 (d-1)+min 1 (d-3)) by omega,
      bb _ (by omega) (by omega),
      show min 1 d+(i+(min 2 (d-1)+min 1 (d-3))) = i+(min 1 d+min 2 (d-1)+min 1 (d-3)) by omega,
      bb _ (by omega) (by omega)]
    rfl
  unfold check at ok
  have result := List.all_eq_true.mp ok p (List.mem_range.mpr pl)
  simp only [show (p==0)=false by simp [Nat.ne_of_gt hp], Bool.false_or, dv,
    show (A-2)/6=m by omega,show (A+1)/2+1=h by omega,←hb] at result
  have f := congrArg (fun z : Nat => z.testBit (i-(2*B+A-p-d))) (beq_iff_eq.mp result)
  simp only [Nat.testBit_and,low_bit,Nat.testBit_shiftRight,
    show 2*B+A-p-d+(i-(2*B+A-p-d))=i by omega] at f
  have ii : i-(2*B+A-p-d)<2*B+1+seamLen m A-(2*B+A-p-d) := by omega
  simp only [ii,decide_true,Bool.and_true] at f
  rw [show _ = false from mask] at f
  contradiction

end IGrid.SeamMini

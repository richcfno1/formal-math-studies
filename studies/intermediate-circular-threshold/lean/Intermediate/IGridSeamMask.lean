import Intermediate.IGridSeam
/-! Kernel-checked bit planes for the short comparisons at an exceptional end. -/
namespace IGrid.Local

def low (a : Nat) := (1 <<< a) - 1

def paint (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b+1 => paint f b ||| ((if f b then 1 else 0) <<< b)

def rows (A H start odd even base : Nat) : Nat → Nat
  | 0 => 0
  | r+1 =>
    let E := (((base ||| (base <<< H)) >>> (2*H-A-2*(start+r))) &&& even)
    let O := ((base >>> (H-A)) &&& odd)
    rows A H start odd even base r ||| ((E ||| O) <<< (r*A))

def planes (A : Nat) (bit : Nat) : Nat × Nat :=
  let H := 2*((A+1)/2+1)
  let m := (A-2)/6
  let odd := paint (fun i => decide ((A-1-i)%2=1)) A
  let even := low A ^^^ odd
  let left := paint (fun i => (unspin m (min A (H-1-i))).testBit bit) H
  let right := paint (fun i => (seamPerm m A (min A (H-1-i))).testBit bit) H
  let L := rows A H (H/2-42) odd even left 42
  let N := paint (fun i => (A-1-i).testBit bit) A
  let V := rows A H 0 odd even right 43
  (L ||| (N <<< (42*A)), V <<< (42*A+1))

def diff (p : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | ⟨l,r⟩ :: rest => (l ^^^ (r >>> p)) ||| diff p rest

def test (A : Nat) : Bool :=
  let ps := (List.range 8).map (planes A)
  let m := (A-2)/6
  (List.range (42*A)).all fun p =>
    p==0 || (
    let d := p/A
    let b := diff p ps
    let c := b ||| (b >>> (min 1 d))
    let s := c ||| (c >>> (min 2 (d-1)))
    let a := 43*A-p-d
    let w := low (42*A+1+seamLen m A-a)
    (((s >>> a) &&& w) == w))


theorem low_bit (n i : Nat) : (low n).testBit i = decide (i<n) := by
  rw [low,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem paint_bit (f : Nat → Bool) (n i : Nat) :
    (paint f n).testBit i = (decide (i<n) && f i) := by
  induction n with
  | zero => simp [paint]
  | succ n ih =>
    rw [paint,Nat.testBit_or,ih,Nat.testBit_shiftLeft]
    by_cases lt : i<n
    · simp [lt,show ¬ i≥n by omega,show i<n+1 by omega]
    by_cases e : i=n
    · subst i; cases f n <;> simp
    have gt : 0 < i-n := by omega
    simp only [show ¬ i<n+1 by omega,lt,decide_false,Bool.false_and,Bool.false_or]
    have one : Nat.testBit 1 (i-n) = false := by
      change Nat.testBit (2^1-1) _ = _
      rw [Nat.testBit_two_pow_sub_one,decide_eq_false (by omega)]
    cases f n <;> simp [one]

private theorem double_bit (f : Nat → Bool) (H i : Nat) (hi : i < 2*H) :
    ((paint f H ||| (paint f H <<< H))).testBit i =
      f (if i<H then i else i-H) := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,paint_bit,paint_bit]
  split
  · rename_i h
    simp [h,show ¬ i≥H by omega]
  · rename_i h
    simp [h,show i≥H by omega,show i-H<H by omega]

private theorem row_bit (A h r j : Nat) (f : Nat → Bool) (ha : A < 2*h) (hr : r<h)
    (hj : j<A) :
    let H := 2*h
    let odd := paint (fun i => decide ((A-1-i)%2=1)) A
    let even := low A ^^^ odd
    let base := paint f H
    let E := (((base ||| (base <<< H)) >>> (2*H-A-2*r)) &&& even)
    let O := ((base >>> (H-A)) &&& odd)
    (E ||| O).testBit j = f (H-1-Grid.slot h r (A-1-j)) := by
  simp only
  rw [Nat.testBit_or, Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,low_bit,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,double_bit _ _ _ (by omega)]
  rw [paint_bit,paint_bit]
  by_cases ho : (A-1-j)%2=1
  · rw [Grid.slot_odd ho]
    simp [ho,hj,show 2*h-1-(A-1-j) < 2*h by omega,show 2*h-A+j = 2*h-1-(A-1-j) by omega]
  · rw [Grid.slot_even (show (A-1-j)%2=0 by omega)]
    simp only [ho,hj,decide_true,decide_false,Bool.xor_false,
      Bool.and_true,Bool.and_false,Bool.or_false]
    congr 1
    by_cases lt : A-1-j+2*r < 2*h
    · rw [Nat.mod_eq_of_lt lt]; split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2*h ≤ A-1-j+2*r),
        Nat.mod_eq_of_lt (by omega : A-1-j+2*r-2*h<2*h)]
      split <;> omega


theorem rows_bit (A h start j : Nat) (f : Nat → Bool) (ha : A < 2*h) (ap : 0<A)
    (num : Nat) (valid : start+num ≤ h) :
    let H := 2*h
    let odd := paint (fun i => decide ((A-1-i)%2=1)) A
    let even := low A ^^^ odd
    let base := paint f H
    (rows A H start odd even base num).testBit j =
      (decide (j/A<num) && f (H-1-Grid.slot h (start+j/A) (A-1-j%A))) := by
  induction num with
  | zero => simp [rows]
  | succ num ih =>
    simp only
    rw [rows,Nat.testBit_or,Nat.testBit_shiftLeft, ih (by omega)]
    by_cases hj : j/A<num
    · simp [hj, show j/A<num+1 by omega,
        show ¬ j≥num*A by have := (Nat.div_lt_iff_lt_mul ap).mp hj; omega]
    by_cases eq : j/A=num
    · have he : j-num*A=j%A := by
        have := Nat.div_add_mod j A
        rw [eq,Nat.mul_comm] at this
        omega
      have lb := (Nat.le_div_iff_mul_le ap).mp (show num ≤ j/A by omega)
      rw [he,row_bit A h (start+num) _ f ha (by omega) (Nat.mod_lt _ ap)]
      simp [eq,lb]
    have ub : j-num*A ≥ A := by
      have := (Nat.le_div_iff_mul_le ap).mp (show num+1 ≤ j/A by omega)
      rw [Nat.add_mul,Nat.one_mul] at this
      omega
    simp only [hj,show ¬ j/A<num+1 by omega,decide_false,Bool.false_and,
      Bool.false_or,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      paint_bit,low_bit,show ¬ j-num*A<A by omega]
    simp


def prior (m A h i : Nat) :=
  if i<42*A then unspin m (slot A h (h-42+i/A) (A-1-i%A)) else A-1-(i-42*A)

def after (m A h j : Nat) :=
  seamPerm m A (slot A h (j/A) (A-1-j%A))

private theorem raw_lt {m A h : Nat} (sh : Grid.Shape m A h) (r x : Nat) (hx : x<A) :
    Grid.slot h r x < 2*h := by
  have := sh.left
  unfold Grid.slot
  split
  · omega
  · exact Nat.mod_lt _ (by omega)

theorem left_bit {m A h : Nat} (sh : Grid.Shape m A h) (ha : 128 ≤ A)
    (bit i : Nat) (hi : i < 43*A) :
    (planes A bit).1.testBit i = (prior m A h i).testBit bit := by
  have := sh.low
  have := sh.high
  have := sh.left
  have := sh.right
  have ap : 0 < A := by omega
  unfold planes
  rw [show (A+1)/2+1=h by omega,show (A-2)/6=m by omega]
  simp only [Nat.mul_div_cancel_left _ (show 0<2 by decide)]
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,paint_bit,
    rows_bit A h (h-42) i _ (by omega) ap 42 (by omega)]
  have e : i/A<42 ↔ i<42*A := Nat.div_lt_iff_lt_mul ap
  unfold prior slot
  by_cases hlt : i < 42*A
  · have bt := raw_lt sh (h-42+i/A) (A-1-i%A) (by omega)
    simp only [e,hlt,decide_true,Bool.true_and,ite_true,show ¬ i≥42*A by omega,
      decide_false,Bool.false_and,Bool.or_false]
    rw [show 2*h-1-(2*h-1-Grid.slot h (h-42+i/A) (A-1-i%A)) =
      Grid.slot h (h-42+i/A) (A-1-i%A) by omega]
  simp [e,hlt,show i≥42*A by omega,show i-42*A<A by omega]

theorem right_bit {m A h : Nat} (sh : Grid.Shape m A h) (ha : 128 ≤ A)
    (bit j : Nat) (hj : j < 43*A) :
    (planes A bit).2.testBit (42*A+1+j) = (after m A h j).testBit bit := by
  have := sh.low
  have := sh.high
  have := sh.left
  have := sh.right
  have ap : 0 < A := by omega
  unfold planes
  rw [show (A+1)/2+1=h by omega,show (A-2)/6=m by omega]
  simp only
  rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,
    rows_bit A h 0 j _ (by omega) ap 43 (by omega)]
  have bt := raw_lt sh (j/A) (A-1-j%A) (by omega)
  simp [show 42*A+1+j≥42*A+1 by omega, (Nat.div_lt_iff_lt_mul ap).mpr hj,after,slot,
    show 2*h-1-(2*h-1-Grid.slot h (j/A) (A-1-j%A)) = Grid.slot h (j/A) (A-1-j%A) by omega]


def Violation (m A h : Nat) : Prop :=
  ∃ i j p d : Nat, i ≤ 42*A + seamLen m A ∧
    A ≤ j+1+d ∧ i+p = 42*A+1+j ∧ 0 < p ∧ d ≤ 41 ∧
    A*d ≤ p ∧ p < A*(d+1) ∧
    (∀ a, a ≤ 3 → a ≤ d → prior m A h (i+a) = after m A h (j+a))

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

theorem test_sound {m A h : Nat} (sh : Grid.Shape m A h) (ha : 128 ≤ A)
    (ok : test A = true) : ¬ Violation m A h := by
  rintro ⟨i,j,p,d,hi,hj,pos,hp,hd,lb,ub,eq⟩
  have ap : 0 < A := by omega
  have dv : p/A=d := Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
  have pl : p < 42*A := (Nat.div_lt_iff_lt_mul ap).mp (by omega)
  have lowD := seamLen_le m A
  have dd := sh.low
  have hh := sh.high
  let ps := (List.range 8).map (planes A)
  have bb (a : Nat) (a1 : a≤3) (a2 : a≤d) :
      (diff p ps).testBit (i+a) = false := by
    apply diff_false
    intro z hz
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
    rw [left_bit sh ha _ _ (by omega),show i+a+p=42*A+1+(j+a) by omega,
      right_bit sh ha _ _ (by omega),eq a a1 a2]
  have mask :
      let b := diff p ps
      let c := b ||| (b >>> (min 1 d))
      (c ||| (c >>> (min 2 (d-1)))).testBit i = false := by
    simp only [Nat.testBit_or,Nat.testBit_shiftRight]
    have b0 := bb 0 (by omega) (by omega)
    rw [Nat.add_zero] at b0
    rw [b0,show min 1 d+i=i+min 1 d by omega,
      bb _ (by omega) (by omega),show min 2 (d-1)+i=i+min 2 (d-1) by omega,
      bb _ (by omega) (by omega),
      show min 1 d+(i+min 2 (d-1)) = i+(min 1 d+min 2 (d-1)) by omega,
      bb _ (by omega) (by omega)]
    rfl
  unfold test at ok
  have result := List.all_eq_true.mp ok p (List.mem_range.mpr pl)
  simp only [show (p==0)=false by simp [Nat.ne_of_gt hp], Bool.false_or, dv,
    show (A-2)/6=m by omega] at result
  have f := congrArg (fun z : Nat => z.testBit (i-(43*A-p-d))) (beq_iff_eq.mp result)
  simp only [Nat.testBit_and,low_bit,Nat.testBit_shiftRight,
    show 43*A-p-d+(i-(43*A-p-d))=i by omega] at f
  have ii : i-(43*A-p-d)<42*A+1+seamLen m A-(43*A-p-d) := by omega
  simp only [ii,decide_true,Bool.and_true] at f
  rw [show _ = false from mask] at f
  contradiction

end IGrid.Local

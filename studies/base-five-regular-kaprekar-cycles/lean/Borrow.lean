import Digits

noncomputable section
namespace Kaprekar
open Finset


open List

/-- Subtraction on a block, with incoming and outgoing borrows. -/
def Cut (i j : ℕ) (xs ys zs : List ℕ) : Prop :=
  ys.length = xs.length ∧ zs.length = xs.length ∧
    val xs + 5^xs.length*j = val ys + val zs + i

variable {i j k a b c d n : ℕ} {xs ys zs us vs ws : List ℕ}

theorem val_append (xs ys : List ℕ) :
    val (xs++ys) = val xs + 5^xs.length * val ys := by
  induction xs with
  | nil => simp [val]
  | cons d ds ih =>
    rw [cons_append,val,ih,length_cons,pow_succ,val]
    ring

theorem Cut.cat (h : Cut i j xs ys zs) (g : Cut j k us vs ws) :
    Cut i k (xs++us) (ys++vs) (zs++ws) := by
  obtain ⟨l,r,t⟩ := h
  obtain ⟨m,s,u⟩ := g
  refine ⟨by simp [l,m],by simp [r,s],?_⟩
  rw [val_append,val_append,val_append,l,r,length_append,pow_add]
  calc
    _ = val xs + 5^xs.length * (val us + 5^us.length*k) := by ring
    _ = val xs + 5^xs.length*j + 5^xs.length*(val vs+val ws) := by rw [u]; ring
    _ = _ := by rw [t]; ring

theorem one_digit (h : a+5*j=b+c+i) : Cut i j [a] [b] [c] := by
  simpa [Cut,val] using h

theorem band (n : ℕ) (h : a+5*i=b+c+i) :
    Cut i i (replicate n a) (replicate n b) (replicate n c) := by
  induction n with
  | zero => simp [Cut,val]
  | succ n ih =>
    simpa [replicate_succ] using (one_digit h).cat ih

def strip (s x y z w p q r m d e f : ℕ) :=
  replicate s 0 ++ replicate x p ++ replicate y q ++ replicate z r ++
    replicate w m ++ replicate z f ++ replicate y e ++ replicate x d ++ replicate s 4

def result (s x y z w : ℕ) :=
  [1] ++ replicate (s-1) 0 ++ replicate x 1 ++ replicate y 2 ++ replicate z 3 ++
  replicate w 4 ++ [0] ++ replicate (z-1) 1 ++ replicate y 2 ++ replicate x 3 ++ replicate s 4

variable {s x y z w p q r m d e f : ℕ}

theorem strip_sub (hs : 0 < s) (hz : 0 < z) (hp : d=p+3) (hq : e=q+2) (hr : f=r+1) :
    Cut 0 0 (strip s x y z w p q r m d e f)
      (strip s x y z w p q r m d e f).reverse (result s x y z w) := by
  have l := (one_digit (a:=0) (b:=4) (c:=1) (i:=0) (j:=1) rfl).cat
    (band (s-1) (a:=0) (b:=4) (c:=0) (i:=1) rfl)
  have t := (one_digit (a:=f) (b:=r) (c:=0) (i:=1) (j:=0) (by omega)).cat
    (band (z-1) (a:=f) (b:=r) (c:=1) (i:=0) (by omega))
  have g :=
    ((((((((l.cat (band x (a:=p) (b:=d) (c:=1) (by omega))).cat
      (band y (a:=q) (b:=e) (c:=2) (by omega))).cat
      (band z (a:=r) (b:=f) (c:=3) (by omega))).cat
      (band w (a:=m) (b:=m) (c:=4) (by omega))).cat t).cat
      (band y (a:=e) (b:=q) (c:=2) (by omega))).cat
      (band x (a:=d) (b:=p) (c:=3) (by omega))).cat
      (band s (a:=4) (b:=0) (c:=4) rfl))
  have join (u v : ℕ) (h : 0 < u) : [v] ++ replicate (u-1) v = replicate u v := by
    rw [singleton_append,← replicate_succ,Nat.sub_add_cancel h]
  rw [join _ _ hs,join _ _ hs,join _ _ hz,join _ _ hz] at g
  simpa only [strip,result,reverse_append,reverse_replicate,append_assoc] using g

theorem result_valid (s x y z w : ℕ) : valid (result s x y z w) := by
  intro d h
  simp [result,List.mem_replicate] at h
  omega

theorem result_hist (hs : 0 < s) (hz : 0 < z) (x y w : ℕ) :
    histogram (result s x y z w) = ⟨s,x+z,2*y,x+z,w+s⟩ := by
  simp [histogram,result,List.count_replicate]
  omega

theorem ribbon (hs : 0 < s) (hz : 0 < z) (hp : d=p+3) (hq : e=q+2) (hr : f=r+1)
    {h : Index} (l : h.down = strip s x y z w p q r m d e f) :
    idx h.size h.delta = ⟨s,x+z,2*y,x+z,w+s⟩ := by
  obtain ⟨_,len,e⟩ := strip_sub (x:=x) (y:=y) (w:=w) (m:=m) hs hz hp hq hr
  rw [← l,down_length] at len
  rw [← l] at e
  simp only [mul_zero,add_zero] at e
  rw [idx,Index.delta,e,Nat.add_sub_cancel_left,← len,digits_val (result_valid _ _ _ _ _),
    result_hist hs hz]

end Kaprekar

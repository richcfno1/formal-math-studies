import Stabilizer

noncomputable section
namespace Kaprekar
open Finset


open List
def shortword (s x y w : ℕ) :=
  [1] ++ replicate (s-1) 0 ++ replicate x 1 ++ replicate y 2 ++
  replicate w 4 ++ [1] ++ replicate (y-1) 2 ++ replicate x 3 ++ replicate s 4

variable {s x y z w p q r m d e f : ℕ}

theorem short_cut (hs : 0 < s) (hy : 0 < y) (hp : d=p+3) (hq : e=q+2) :
    Cut 0 0 (strip s x y 0 w p q r m d e f)
      (strip s x y 0 w p q r m d e f).reverse (shortword s x y w) := by
  have l := (one_digit (a:=0) (b:=4) (c:=1) (i:=0) (j:=1) rfl).cat
    (band (s-1) (a:=0) (b:=4) (c:=0) (i:=1) rfl)
  have t := (one_digit (a:=e) (b:=q) (c:=1) (i:=1) (j:=0) (by omega)).cat
    (band (y-1) (a:=e) (b:=q) (c:=2) (i:=0) (by omega))
  have g :=
    ((((((l.cat (band x (a:=p) (b:=d) (c:=1) (by omega))).cat
      (band y (a:=q) (b:=e) (c:=2) (by omega))).cat
      (band w (a:=m) (b:=m) (c:=4) (by omega))).cat t).cat
      (band x (a:=d) (b:=p) (c:=3) (by omega))).cat
      (band s (a:=4) (b:=0) (c:=4) rfl))
  have join (u v : ℕ) (h : 0 < u) : [v] ++ replicate (u-1) v = replicate u v := by
    rw [singleton_append,← replicate_succ,Nat.sub_add_cancel h]
  rw [join _ _ hs,join _ _ hs,join _ _ hy,join _ _ hy] at g
  simpa only [strip,shortword,reverse_append,reverse_replicate,append_assoc,replicate_zero,
    nil_append,append_nil,reverse_nil] using g

def F (i : Index) := idx i.size i.delta
def reduce (i : Index) : Triple := ⟨i.d1,i.d2,i.d4-i.d0⟩

theorem short_zero (hs : 0 < s) (hy : 0 < y) (hp : d=p+3) (hq : e=q+2)
    {h : Index} (l : h.down = strip s x y 0 w p q r m d e f) : (F h).d0=s-1 := by
  obtain ⟨_,len,t⟩ := short_cut (x:=x) (r:=r) (w:=w) (m:=m) (f:=f) hs hy hp hq
  rw [← l,down_length] at len
  rw [← l] at t
  simp only [mul_zero,add_zero] at t
  have v : valid (shortword s x y w) := by
    intro d h
    simp [shortword,mem_replicate] at h
    omega
  rw [F,idx,Index.delta,t,Nat.add_sub_cancel_left,← len,digits_val v]
  simp [histogram,shortword,List.count_replicate]

def Cert (i j : Index) : Prop :=
  j.d0 ≤ i.d0 ∧ (j.d0=i.d0 → j.regular →
    j.d1=j.d3 ∧ (i.d1=i.d3 → branch i.d1 i.d2 (i.d4-i.d0) (reduce j)))

theorem certificate (hs : 0 < s) (hy : z=0 → 0<y)
    (hp : d=p+3) (hq : e=q+2) (hr : f=r+1)
    {h : Index} (l : h.down = strip s x y z w p q r m d e f)
    (t : h.d0=s)
    (u : 0<y → 0<z → 0<w → h.d1=h.d3 → branch h.d1 h.d2 (h.d4-h.d0) (out x y z w)) :
    Cert h (F h) := by
  by_cases k : z=0
  · subst z
    have a := short_zero hs (hy rfl) hp hq l
    exact ⟨by omega,by intro v; omega⟩
  have p : F h = ⟨s,x+z,2*y,x+z,w+s⟩ := ribbon hs (by omega) hp hq hr l
  rw [p]
  simp only [Cert,Index.regular,reduce,t,Nat.add_sub_cancel]
  refine ⟨le_rfl,fun _ h₁ => ⟨trivial,?_⟩⟩
  rw [← t] at *
  exact u (by omega) (by omega) (by omega)

end Kaprekar

import Agree
import Marks
namespace Powers
variable {α : Type} {u v w : List α} {β : Cut} {x g : ℕ}

def Charge (β : Cut) (w z : List α) (x : ℕ) :=
  ∃ (d : Bool) (b : ℕ), Mark d b x ∧
    if d then Aligned β w.reverse z.reverse b (w.length-x) else Aligned β w z b x

theorem Charge.unique (f : Free β w) (h : Charge β w u x) (k : Charge β w v x) : u=v := by
  obtain ⟨d,b,m,a⟩ := h
  obtain ⟨e,c,n,t⟩ := k
  obtain ⟨rfl,rfl⟩ := m.unique n
  cases d with
  | false => exact Aligned.unique f a t
  | true =>
    have u := Aligned.unique f.reflect a t
    simpa using congrArg List.reverse u

/-- Moving forward by multiples of 4b preserves the mark. -/
theorem shifted {b x : ℕ} (m : Mark false b x) (i : ℕ) :
    Mark false b (x+4*(i*b)) := by
  obtain ⟨k,t,e,rfl⟩ := m
  refine ⟨k,t+i,e,?_⟩
  rw [←Nat.mul_assoc,←Nat.add_mul,Nat.mul_add]
  congr 1
  omega

theorem assign {l r p b x : ℕ} (d : Insertion w u g) (t : Violation β u l r p)
    (a : b≤p) (c : p<2*b) (m : Mark false b x)
    (L : l+p+2*b≤x) (R : x+2*b+p+2*b<r) :
    ∃ j, x≤j ∧ j≤x+2*b ∧ 0<j ∧ j≤w.length ∧ Charge β w u j := by
  have len := d.size.2
  have v := t.inside
  by_cases h : x≤g
  · exact ⟨x,by omega,by omega,by omega,by omega,false,b,m,⟨g,l,r,p,a,c,L,h,d,t⟩⟩
  · exact ⟨x+2*b,by omega,by omega,by omega,by omega,true,b,opposite m,
      ⟨_,_,_,p,a,c,by omega,by omega,d.reflect,t.reflect⟩⟩

def Room (β : Cut) (k : ℕ) := (↑(4*k+8) : ℝ)≤β.value

/-- Above the cutoff 4k+8, each bad extension has k distinct charges. -/
theorem charges {k : ℕ} (d : Insertion w u g) (h : Bad β u) (e : Room β k) :
    ∃ f : Fin k → ℕ, Function.Injective f ∧
      ∀ i, 0<f i ∧ f i≤w.length ∧ Charge β w u (f i) := by
  obtain ⟨l,r,p,t⟩ := h
  have bound := t.long (m:=4*k+8) e
  obtain ⟨j,a,c⟩ := scale t.pos
  let b := 2^j
  have bp : 0<b := Nat.two_pow_pos _
  have le : b≤p := a
  obtain ⟨x,m,_,L,R⟩ := mark_exists (b:=b) (l:=l+p+2*b) (r:=l+p+6*b-1)
    false (k:=j) rfl (by omega)
  let y (i : Fin k) := x+4*(i.val*b)
  have block (i : Fin k) : y i+2*b+p+2*b<r := by
    have g := (Nat.mul_le_mul_right b i.isLt).trans (Nat.mul_le_mul_left k le)
    rw [Nat.succ_mul] at g
    rw [Nat.add_mul,Nat.mul_assoc] at bound
    unfold y
    omega
  have part (i : Fin k) := assign d t le c (shifted m i.val) (by omega) (block i)
  let f (i : Fin k) := (part i).choose
  have property (i : Fin k) :
      y i≤f i ∧ f i≤y i+2*b ∧ 0<f i ∧ f i≤w.length ∧ Charge β w u (f i) :=
    (part i).choose_spec
  refine ⟨f,?_,fun i => (property i).2.2⟩
  have inc {i j : Fin k} (u : i.val<j.val) : f i<f j := by
    have ⟨li,hi,_⟩ := property i
    have ⟨lj,hj,_⟩ := property j
    have g := Nat.mul_le_mul_right b u
    rw [Nat.succ_mul] at g
    unfold y at *
    omega
  intro i j eq
  rcases Nat.lt_trichotomy i.val j.val with u|u|u
  · have := inc u;omega
  · exact Fin.ext u
  · have := inc u;omega
end Powers

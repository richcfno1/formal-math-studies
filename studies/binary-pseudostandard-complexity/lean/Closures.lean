import Mathlib.Data.Nat.Find
namespace SixN
open scoped Classical

abbrev Stream := Nat → Bool

/-- e = false for reversal, e = true for exchange after reversal. -/
def Mirror (u : Stream) (l : Nat) (e : Bool) :=
  ∀ i j, i+j+1=l → u i=(u j ^^ e)

def Pal (u : Stream) (l : Nat) := ∃ e, Mirror u l e

def Next (u : Stream) (m p : Nat) :=
  m<p ∧ Pal u m ∧ Pal u p ∧ ∀ i, m<i → i<p → ¬Pal u i

/-- The length-p prefix is a shortest e-palindrome extending the
length-m prefix followed by the one letter u m. -/
def Closes (u : Stream) (m p : Nat) (e : Bool) :=
  m<p ∧ Mirror u p e ∧
  ∀ v q, m<q → Mirror v q e → (∀ i≤m, v i=u i) → p≤q

def Directed (u letters flips : Stream) (lengths : Nat → Nat) :=
  lengths 0=0 ∧ ∀ k, u (lengths k)=letters k ∧
    Closes u (lengths k) (lengths (k+1)) (flips k)

def Generalized (u : Stream) := ∃ letters flips lengths, Directed u letters flips lengths

variable {u v letters flips : Stream} {m p q n : Nat} {e t : Bool}

theorem one (u : Stream) : Mirror u 1 false := by
  intro i j h
  rw [show i=j by omega, Bool.xor_false]

theorem Mirror.unique (a : Mirror u m e) (b : Mirror u m t) (h : 0<m) : e=t := by
  exact Bool.xor_right_inj.mp ((a 0 (m-1) (by omega)).symm.trans (b _ _ (by omega)))

theorem Closes.bound (c : Closes u m p e) (b : m<q) (upper : q≤2*m+2)
    (h : ∀ i j, i≤m → j≤m → i+j+1=q → u i=(u j ^^ e)) : p≤q := by
  let v := fun i => if i≤m then u i else (u (q-1-i) ^^ e)
  refine c.2.2 v q b ?_ (fun i a => by simp [v,a])
  intro i j a
  dsimp [v]
  rw [show q-1-i=j by omega,show q-1-j=i by omega]
  split <;> split
  · exact h _ _ (by omega) (by omega) a
  · simp
  · rfl
  · omega

theorem Closes.upper (c : Closes u m p e) : p≤2*m+2 :=
  c.bound (by omega) (by omega) (fun i j a b h => by omega)

theorem Mirror.shift (a : Mirror u m e) (b : Mirror u p t) (hm : m≤p)
    (i : Nat) (hi : i<m) :
    u (p-m+i)=((u i ^^ e) ^^ t) := by
  rw [b _ (m-1-i) (by omega), a (m-1-i) i (by omega)]

/-- Even a pseudopalindromic prefix skipped by a directive step
is a shortest closure of that step's starting prefix and letter. -/
theorem Closes.intermediate (c : Closes u m p t) (b : Mirror u n e)
    (lo : m<n) (hi : n≤p) : Closes u m n e := by
  refine ⟨lo,b,?_⟩
  intro v q mq z read
  by_contra bad
  have h : p ≤ q+(p-n) := by
    apply c.bound (by omega) (by have := c.upper;omega)
    intro i j im jm ij
    have x := z (i-(p-n)) j (by omega)
    rw [read _ (by omega),read _ jm] at x
    have y := b.shift c.2.1 hi (i-(p-n)) (by omega)
    rw [show p-n+(i-(p-n))=i by omega,x] at y
    simpa using y
  omega

theorem Directed.grows {l : Nat → Nat} (d : Directed u letters flips l) (k : Nat) :
    k≤l k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have := (d.2 k).2.1
    omega

theorem Generalized.long (g : Generalized u) (n : Nat) : ∃ p, n≤p ∧ Pal u p := by
  obtain ⟨a,b,l,h⟩ := g
  exact ⟨l (n+1), Nat.le_trans (Nat.le_succ _) (h.grows _),b n,(h.2 n).2.2.1⟩

theorem Generalized.normal (g : Generalized u) (a : Next u m p)
    (b : Mirror u p e) : Closes u m p e := by
  obtain ⟨x,y,l,h⟩ := g
  have mp := a.1
  have ex : ∃ k, p≤l k := ⟨p,h.grows _⟩
  let k := Nat.find ex
  have lim : p≤l k := Nat.find_spec ex
  have kl : l (k-1)<p := by
    have pos : k≠0 := by intro eq;rw [eq,h.1] at lim;omega
    exact Nat.lt_of_not_ge (Nat.find_min ex (m:=k-1) (show k-1<k by omega))
  have km : l (k-1)≤m := by
    by_contra bad
    apply a.2.2.2 _ (by omega) kl
    cases r : k-1 with
    | zero => rw [r,h.1] at bad;omega
    | succ s => exact ⟨y s,(h.2 s).2.2.1⟩
  have c := (h.2 (k-1)).2
  rw [show k-1+1=k by
    by_cases t : k=0
    · rw [t,h.1] at lim;omega
    omega] at c
  have d := c.intermediate b kl lim
  exact ⟨mp,b,fun v q uq r read => d.2.2 v q (by omega) r (fun i f => read _ (by omega))⟩

end SixN

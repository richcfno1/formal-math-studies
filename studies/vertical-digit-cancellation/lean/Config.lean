import Rows
import Sieve

namespace Vertical

def p (u v : ℕ) := 100*u + 90*v
def q (u v : ℕ) := 91*u + 90*v
def residue (h u : ℕ) := ((u%9)^5*h)%9
def t (h m j u i : ℕ) := 432*10^(m-j-4) + 9*i + residue h u
def w (h u s : ℕ) := 9*(s+1) + residue h u

theorem inverse (u : ℕ) (hu : ¬3 ∣ u) : ((u%9)^5*(u%9))%9 = 1 := by
  have := Nat.mod_lt u (by decide : 0 < 9)
  have eq : u%9 = 1 ∨ u%9 = 2 ∨ u%9 = 4 ∨ u%9 = 5 ∨ u%9 = 7 ∨ u%9 = 8 := by omega
  rcases eq with e|e|e|e|e|e <;> rw [e] <;> decide

theorem residue_ok (h u z a : ℕ) (hu : ¬3 ∣ u) (hz : z%9=u%9)
    (ha : a%9=residue h u) : a*z%9=h%9 := by
  have e := inverse u hu
  rw [Nat.mul_mod_mod] at e
  rw [Nat.mul_mod,hz,ha,residue,← Nat.mul_mod, mul_right_comm, Nat.mul_mod, e]
  simp

theorem splitPow {m j : ℕ} (l : j+4 ≤ m) :
    10^m = 10000*10^(m-j-4)*10^j := by
  have a := congrArg (fun e : ℕ => (10:ℕ)^e) (show m=4+(m-j-4)+j by omega)
  simp only [pow_add] at a
  exact a

structure Valid (m k j u v i s : ℕ) : Prop where
  left : j+4 ≤ m
  right : j+4 ≤ k
  pair : (u,v) ∈ Sieve.pairs (10^j)
  fst : i < 10^(m-j-4)
  snd : s < 10^(k-j-4)

namespace Valid
variable {m k j u v i s : ℕ}

theorem ready {h z : ℕ} (a : Valid m k j u v i s) (hh : 0 < h ∧ h < 10)
    (hz : z=p u v ∨ z=q u v) :
    Ready h m k (t h m j u i*z) (w h u s*z) := by
  obtain ⟨pu,pv,hu,hv,sum,nt,_⟩ := Sieve.pair_spec a.pair
  have lo : 90*10^j ≤ 4*z := by unfold p q at hz; omega
  have hi : z ≤ 190*10^j := by unfold p q at hz; omega
  have modz : z%9=u%9 := by unfold p q at hz; omega
  have tr : residue h u < 9 := Nat.mod_lt _ (by decide)
  have tt := a.fst
  have tw := a.snd
  have pz : 0 < z := by unfold p q at hz; omega
  refine ⟨hh,Nat.pow_le_pow_right (n:=10) (i:=4) (by decide) (by have := a.left; omega),
    ?_,?_,⟨?_,?_⟩,residue_ok h u z _ nt modz ?_,residue_ok h u z _ nt modz ?_⟩
  · have gl : 432*10^(m-j-4) ≤ t h m j u i := by unfold t; omega
    have l := Nat.mul_le_mul gl lo
    rw [splitPow a.left]
    nlinarith
  · have gh : t h m j u i ≤ 441*10^(m-j-4) := by unfold t; omega
    have r := Nat.mul_le_mul gh hi
    rw [splitPow a.left]
    nlinarith
  · unfold w
    positivity
  · have gw : w h u s ≤ 18*10^(k-j-4) := by unfold w; omega
    have r := Nat.mul_le_mul gw hi
    rw [splitPow a.right]
    have : 0 < 10^(k-j-4) * (10:ℕ)^j := by positivity
    nlinarith
  · unfold t
    omega
  · unfold w
    omega

def value (h m k j u i s z : ℕ) := row h k (t h m j u i*z) (w h u s*z)

theorem mark {h : ℕ} (a : Valid m k j u v i s) (hh : 0 < h ∧ h < 10) :
    Mark h (m+1+k) (value h m k j u i s (p u v))
      (value h m k j u i s (q u v)) k := by
  apply (a.ready hh (Or.inl rfl)).source (a.ready hh (Or.inr rfl))
  · apply (Nat.mul_lt_mul_left (by unfold t; positivity : 0 < t h m j u i)).mpr
    have := (Sieve.pair_spec a.pair).1
    unfold p q
    omega
  · ring

end Valid
end Vertical

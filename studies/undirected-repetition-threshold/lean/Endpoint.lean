import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import URT.Literal
import URT.Lower

namespace URT.Paper

/-- Real exponent, with a possibly empty intervening word. -/
noncomputable def exponent {k : Nat} (x y z : Word k) : ℝ :=
  ((x ++ y ++ z).length : ℝ) / (x ++ y).length

def free {k : Nat} (u : Stream k) (α : ℝ) : Prop :=
  ∀ x y z, repetition u x y z → exponent x y z < α

def plusFree {k : Nat} (u : Stream k) (α : ℝ) : Prop :=
  ∀ x y z, repetition u x y z → exponent x y z ≤ α

def avoidable (k : Nat) : Set ℝ := {α | 1<α ∧ α≤2 ∧ ∃ u : Stream k, free u α}

noncomputable def threshold (k : Nat) : ℝ := sInf (avoidable k)

noncomputable def target (k : Nat) : ℝ := (((k-2)+1 : Nat) : ℝ) / (↑(k-2 : Nat) : ℝ)

variable {k : Nat}

theorem formula (hk : 4 ≤ k) : target k = ((k : ℝ)-1)/(k-2) := by
  rw [target,show k-2+1=k-1 by omega, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_one,Nat.cast_ofNat]

theorem limits (hk : 4 ≤ k) : 1 < target k ∧ target k < 2 := by
  have hp : 0 < (↑(k-2 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [target,lt_div_iff₀ hp,div_lt_iff₀ hp,one_mul]
  exact ⟨by exact_mod_cast (by omega : k-2<k-2+1),
    by exact_mod_cast (by omega : k-2+1<2*(k-2))⟩

theorem ratio (hk : 4 ≤ k) {p r : Nat} (hp : 0 < p) :
    ((↑(p+r : Nat) : ℝ)/p ≤ target k ↔ (k-2)*r ≤ p) ∧
    (target k ≤ (↑(p+r : Nat) : ℝ)/p ↔ p ≤ (k-2)*r) := by
  have ha : 0 < (↑(k-2 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : 0 < (↑p : ℝ) := Nat.cast_pos.mpr hp
  rw [target,div_le_div_iff₀ hb ha,div_le_div_iff₀ ha hb,← Nat.cast_mul,← Nat.cast_mul,
    Nat.cast_le,Nat.cast_le,Nat.mul_comm (p+r),Nat.mul_add,Nat.succ_mul]
  omega

theorem safe_iff (hk : 4 ≤ k) (u : Stream k) : Safe u ↔ plusFree u (target k) := by
  constructor
  · intro h x y z rep
    obtain ⟨hr,le,len,i,match'⟩ := from_pair rep
    rw [exponent,List.length_append,len]
    exact (ratio hk (Nat.lt_of_lt_of_le hr le)).1.mpr (h _ _ _ hr le match')
  · intro h i p r hr le e
    obtain ⟨x,y,z,rep,len,total⟩ := to_pair hr le e
    have b := h x y z rep
    rw [exponent,len,total] at b
    exact (ratio hk (show 0<p by omega)).1.mp b

theorem forced (hk : 4 ≤ k) (u : Stream k) :
    ∃ x y z, repetition u x y z ∧ target k ≤ exponent x y z := by
  obtain ⟨_,p,r,hr,le,e,h⟩ := lower k hk u
  obtain ⟨x,y,z,rep,len,total⟩ := to_pair hr le e
  refine ⟨x,y,z,rep,?_⟩
  rw [exponent,len,total]
  exact (ratio hk (show 0<p by omega)).2.mpr h

theorem interval (hk : 4 ≤ k) (big : Upper k) :
    avoidable k = Set.Ioc (target k) 2 := by
  apply Set.ext
  intro α
  constructor
  · rintro ⟨_,high,u,h⟩
    obtain ⟨x,y,z,rep,le⟩ := forced hk u
    exact ⟨lt_of_le_of_lt le (h x y z rep),high⟩
  · rintro ⟨low,high⟩
    obtain ⟨u,h⟩ := big
    exact ⟨lt_trans (limits hk).1 low,high,u,fun x y z e =>
      lt_of_le_of_lt ((safe_iff hk u).mp h _ _ _ e) low⟩

theorem infimum (hk : 4 ≤ k) (big : Upper k) :
    threshold k = ((k : ℝ)-1)/(k-2) := by
  rw [threshold,interval hk big,csInf_Ioc (limits hk).2,formula hk]

end URT.Paper

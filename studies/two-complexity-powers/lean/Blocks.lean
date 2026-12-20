import Packing

noncomputable section
namespace Twos
open scoped Classical


/-- Empty products carry no nodes. -/
def Small (x c : ℕ) : Prop := Build x c ∨ (x=1 ∧ c=0)

variable {x y i j r s k : ℕ}

theorem Small.mul (a : Small x i) (b : Small y j) : Small (x*y) (i+j) := by
  rcases a with a|⟨rfl,rfl⟩
  · rcases b with b|⟨rfl,rfl⟩
    · exact Or.inl (a.mul b)
    · rw [mul_one,add_zero];exact Or.inl a
  · simpa using b

theorem Build.power (e : Build x i) (r : ℕ) : Small (x^r) (i*r) := by
  induction r with
  | zero => exact Or.inr ⟨pow_zero _,mul_zero _⟩
  | succ r ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul (Or.inl e)

theorem Small.valid (e : Small x i) (h : 1 < x) : Build x i := by
  exact e.resolve_right (fun hv => by omega)

theorem pack_build (hp : Pack r s k) (h : 0 < r+s) :
    ∃ c, Build (6^r*10^s) c ∧ c+k=3*r+4*s := by
  obtain ⟨a,b,u,v,hr,hs,hk⟩ := hp
  let p := r-(16*a+8*u+2*v)
  let q := s-(10*b+u+6*v)
  have ep : r = 16*a+8*u+2*v+p := by unfold p;omega
  have eq : s = 10*b+u+6*v+q := by unfold q;omega
  have E := (((((six16.power a).mul (ten10.power b)).mul (product81.power u)).mul
    (product26.power v)).mul (six.power p)).mul (ten.power q)
  have he : (6^16)^a * (10^10)^b * (6^8*10)^u * (6^2*10^6)^v * 6^p * 10^q =
      6^r*10^s := by
    rw [ep,eq]
    simp only [pow_add,pow_mul,mul_pow]
    ring
  rw [he] at E
  have hv : 1 < (6:ℕ)^r * 10^s := by
    have h1 : 1 ≤ (6:ℕ)^r := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ (10:ℕ)^s := Nat.one_le_pow _ _ (by decide)
    rcases Nat.eq_zero_or_pos r with he|he
    · have ht := Nat.one_lt_pow (show s ≠ 0 by omega) (by decide : 1<10)
      nlinarith
    · have ht := Nat.one_lt_pow he.ne' (by decide : 1<6)
      nlinarith
  exact ⟨_,E.valid hv,by omega⟩

theorem mixed (m : ℕ) (hp : Pack r s k) (h : 0 < r+s) :
    cost (2^m*6^r*10^s)+k ≤ m+3*r+4*s := by
  obtain ⟨c,e,he⟩ := pack_build hp h
  rw [mul_assoc]
  have := (e.scale m).cost_le
  omega

theorem mixed_best (m : ℕ) (h : 0 < r+s) :
    cost (2^m*6^r*10^s)+saving r s ≤ m+3*r+4*s :=
  mixed m (best r s).1 h

end Twos

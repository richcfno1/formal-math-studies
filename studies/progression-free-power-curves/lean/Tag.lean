import Ternary
namespace Curved
noncomputable section

def tag (m x : ℕ) := 3^m * (1+3*x)

theorem commonTag {m n p x y z : ℕ}
    (h : tag m x + tag p z = 2*tag n y) : m=n ∧ p=n ∧ x+z=2*y := by
  induction m generalizing n p with
  | zero =>
    cases n <;> cases p <;>
      simp only [tag,pow_zero,one_mul,pow_succ',mul_assoc] at h <;> omega
  | succ m ih =>
    cases n with
    | zero =>
      cases p <;> simp only [tag,pow_zero,one_mul,pow_succ',mul_assoc] at h <;> omega
    | succ n =>
      cases p with
      | zero =>
        simp only [tag,pow_zero,one_mul,pow_succ',mul_assoc] at h
        omega
      | succ p =>
        have step (a b : ℕ) : tag (a+1) b = 3*tag a b := by
          rw [tag,tag,pow_succ',mul_assoc]
        rw [step,step,step] at h
        obtain ⟨e,f,g⟩ := ih (n:=n) (p:=p) (by omega)
        exact ⟨congrArg Nat.succ e,congrArg Nat.succ f,g⟩

def point (m x : ℕ) := tag m (cell m x)

def Net (n : ℕ) : Prop := ∃ m x : ℕ, x<2^((m+1)^2) ∧ n=point m x

theorem thin {u v w : ℕ} (hu : Net u) (hv : Net v) (hw : Net w) (h : u+w=2*v) :
    u=v ∧ w=v := by
  obtain ⟨m,x,hx,rfl⟩ := hu
  obtain ⟨n,y,hy,rfl⟩ := hv
  obtain ⟨p,z,_,rfl⟩ := hw
  obtain ⟨rfl,rfl,g⟩ := commonTag h
  have e := noCell hx hy g
  subst x
  exact ⟨rfl,by omega⟩

def width (m : ℕ) := 3^(5*(m+1))

theorem locate (m x : ℕ) :
    width m*x < point m x ∧ point m x < width m*(x+1) := by
  have h : 2*code m x<3^(4*(m+1)) := narrow _ _
  have e : width m=3^m*(3*3^(4*(m+1))) := by
    rw [width,show 5*(m+1)=m+(4*(m+1)+1) by omega,pow_add,pow_succ' 3 (4*(m+1))]
  unfold point tag cell
  rw [e,mul_assoc,mul_assoc (3^m)]
  constructor
  · apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    rw [mul_assoc]
    omega
  · apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    rw [mul_assoc 3 _ (x+1),mul_add _ x,mul_one]
    omega

end
end Curved

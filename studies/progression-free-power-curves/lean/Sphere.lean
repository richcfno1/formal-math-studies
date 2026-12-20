import Basis
namespace Curved
noncomputable section

theorem separate {a b c u v w t : ℕ} (h : a+t*u + (c+t*w) = 2*(b+t*v))
    (ha : a+c < 2*b+t) (hb : 2*b < a+c+t) :
    a+c = 2*b ∧ u+w = 2*v := by
  have eq : u+w = 2*v := by
    rcases lt_trichotomy (u+w) (2*v) with l|e|g
    · nlinarith [Nat.mul_le_mul_left t (show u+w+1 ≤ 2*v from l)]
    · exact e
    · nlinarith [Nat.mul_le_mul_left t (show 2*v+1 ≤ u+w from g)]
  exact ⟨by nlinarith [congrArg (t*·) eq],eq⟩

theorem splitAP {b x y z : ℕ} (hb : 0<b) (h : x+z=2*y)
    (h₁ : band b x = band b y) (h₂ : band b z = band b y) :
    x%(2*b) + z%(2*b) = 2*(y%(2*b)) ∧ x/(2*b)+z/(2*b) = 2*(y/(2*b)) := by
  have hx := Nat.mod_lt x (show 0<2*b by omega)
  have hy := Nat.mod_lt y (show 0<2*b by omega)
  have hz := Nat.mod_lt z (show 0<2*b by omega)
  apply separate (t:=2*b)
  · simpa only [Nat.mod_add_div]
  all_goals
    unfold band at h₁ h₂
    split_ifs at h₁ h₂ <;> omega

theorem convex {a b c : ℕ} (h : a+c=2*b) :
    2*b^2 ≤ a^2+c^2 ∧ (a^2+c^2 = 2*b^2 → a=b) := by
  have e := congrArg (·^2) h
  constructor
  · nlinarith [sq_nonneg ((a : ℤ)-c)]
  · intro he
    rcases lt_trichotomy a b with l|q|g
    · nlinarith
    · exact q
    · nlinarith


theorem sameMask {b d x y z : ℕ} (hb : 0<b) (h : x+z=2*y)
    (h₁ : mask b d x = mask b d y) (h₂ : mask b d z = mask b d y) :
    2*energy b d y ≤ energy b d x+energy b d z ∧
    (x < (2*b)^d → y < (2*b)^d → energy b d x+energy b d z=2*energy b d y → x=y) := by
  induction d generalizing x y z with
  | zero =>
    simp only [energy,pow_zero]
    omega
  | succ d ih =>
    obtain ⟨l,r⟩ := peel h₁
    obtain ⟨u,v⟩ := peel h₂
    obtain ⟨f,g⟩ := splitAP hb h l u
    obtain ⟨small,eq⟩ := convex f
    obtain ⟨big,rest⟩ := ih g r v
    simp only [energy,pow_succ (2*b) d]
    refine ⟨by omega,fun hx hy e => ?_⟩
    have e₁ := eq (by omega)
    have e₂ := rest ((Nat.div_lt_iff_lt_mul (by omega)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by omega)).mpr hy) (by omega)
    calc
      x = x%(2*b)+2*b*(x/(2*b)) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [e₁,e₂,Nat.mod_add_div]

theorem exclude {b d x y z : ℕ} (hb : 0<b) (hx : x<(2*b)^d) (hy : y<(2*b)^d)
    (h : x+z=2*y) (h₁ : color b d x=color b d y) (h₂ : color b d z=color b d y) : x=y := by
  obtain ⟨u,v⟩ := same h₁
  obtain ⟨i,j⟩ := same h₂
  exact (sameMask hb h u i).2 hx hy (by omega)

end
end Curved

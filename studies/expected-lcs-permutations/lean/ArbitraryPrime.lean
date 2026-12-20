import BaseCase

namespace Permutations
namespace Prime

abbrev Poly (p : ℕ) := ZMod p × ZMod p × ZMod p
abbrev Input (p : ℕ) (B : Type) := ZMod p × B × B

variable {p : ℕ} [Fact (Nat.Prime p)] {B : Type}

theorem two_nonzero (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have v := ZMod.val_natCast p 2
  rw [Nat.mod_eq_of_lt hp] at v
  norm_num at v
  intro e
  rw [e,ZMod.val_zero] at v
  contradiction

def value (t : ZMod p) (x : Poly p) : ZMod p := x.1*t^2 + x.2.1*t + x.2.2
def slope (t : ZMod p) (x : Poly p) : ZMod p := 2*x.1*t + x.2.1

theorem reconstruct {t : ZMod p} {x y : Poly p} (hm : value t x = value t y)
    (hd : slope t x = slope t y) (ha : x.1 = y.1) : x = y := by
  unfold slope at hd
  rw [ha] at hd
  have hb := add_left_cancel hd
  unfold value at hm
  rw [ha, hb] at hm
  exact Prod.ext ha (Prod.ext hb (add_left_cancel hm))

theorem slope_sum (s t : ZMod p) (x : Poly p) :
    (s-t)*(slope s x + slope t x) = 2*(value s x - value t x) := by
  unfold slope value
  ring

theorem slope_diff (s t : ZMod p) (x : Poly p) :
    slope s x - slope t x = (2*(s-t))*x.1 := by
  unfold slope
  ring

theorem two_sites (hp : 2 < p) {s t : ZMod p} (d : s ≠ t) {x y : Poly p}
    (hs : value s x = value s y) (ht : value t x = value t y)
    (ls : (slope s x).val ≤ (slope s y).val) (lt : (slope t x).val ≤ (slope t y).val)
    (carry : ((slope s x).val + (slope t x).val) / p =
      ((slope s y).val + (slope t y).val) / p) : x = y := by
  have hm : slope s x + slope t x = slope s y + slope t y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr d)
    rw [slope_sum, slope_sum, hs, ht]
  have rem := congrArg ZMod.val hm
  rw [ZMod.val_add, ZMod.val_add] at rem
  have total : (slope s x).val + (slope t x).val = (slope s y).val + (slope t y).val := by
    calc
      _ = _ := (Nat.div_add_mod _ p).symm
      _ = _ := by rw [carry, rem]
      _ = _ := Nat.div_add_mod _ p
  have es : slope s x = slope s y := ZMod.val_injective p (by omega)
  have et : slope t x = slope t y := ZMod.val_injective p (by omega)
  apply reconstruct hs es
  apply mul_left_cancel₀ (mul_ne_zero (two_nonzero hp) (sub_ne_zero.mpr d))
  rw [← slope_diff, ← slope_diff, es, et]


def score (r : B → ZMod p → ℕ) (z : Input p B) (x : Poly p) : ℕ :=
  p * (p * r z.2.1 (value z.1 x) + (slope z.1 x).val) + r z.2.2 x.1

variable {r : B → ZMod p → ℕ}

theorem top (bd : ∀ b x, r b x < p) {z : Input p B} {x y : Poly p}
    (h : score r z x ≤ score r z y) :
    r z.2.1 (value z.1 x) ≤ r z.2.1 (value z.1 y) :=
  lex_first (ZMod.val_lt (slope z.1 y)) (lex_first (bd z.2.2 y.1) h)

theorem middle (bd : ∀ b x, r b x < p) {z : Input p B} {x y : Poly p}
    (h : score r z x ≤ score r z y) (e : value z.1 x = value z.1 y) :
    (slope z.1 x).val ≤ (slope z.1 y).val :=
  lex_second (lex_first (bd z.2.2 y.1) h) (congrArg (r z.2.1) e)

theorem bottom {z : Input p B} {x y : Poly p} (h : score r z x ≤ score r z y)
    (e : value z.1 x = value z.1 y) (d : slope z.1 x = slope z.1 y) :
    r z.2.2 x.1 ≤ r z.2.2 y.1 := by
  unfold score at h
  rw [e, d] at h
  exact Nat.le_of_add_le_add_left h

theorem score_inj (inj : ∀ b, Function.Injective (r b)) (bd : ∀ b x, r b x < p)
    (z : Input p B) : Function.Injective (score r z) := by
  intro x y h
  have e := inj _ (le_antisymm (top bd h.le) (top bd h.ge))
  have d := ZMod.val_injective p
    (le_antisymm (middle bd h.le e) (middle bd h.ge e.symm))
  exact reconstruct e d (inj _ (le_antisymm (bottom h.le e d) (bottom h.ge e.symm d.symm)))

end Prime
end Permutations

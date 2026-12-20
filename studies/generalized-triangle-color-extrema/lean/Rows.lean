import Pairs

/-! Numerical restrictions for the rows through a repeated triple. -/
namespace ColoredF5

theorem avoid_left {x y z : ℕ} (p : legal x y z) (e : x = 2) :
    y = 0 ∨ z = 0 := by unfold legal at p; omega

theorem avoid_right {x y z : ℕ} (p : legal x y z) (e : z = 2) :
    x = 0 ∨ y = 0 := by unfold legal at p; omega

theorem legal_sum {x y z : ℕ} (p : legal x y z) (a : x ≤ 2) (b : y ≤ 2)
    (c : z ≤ 2) : x + y + z ≤ 4 := by unfold legal at p; omega

theorem legal_pair {x y z : ℕ} (p : legal x y z) (a : x ≤ 2) (b : y ≤ 2)
    (c : z ≠ 0) : x + y ≤ 2 := by unfold legal at p; omega

/-- The two complementary triples of g-entries are themselves legal triples of weights. -/
theorem five_rows {a b c d e f x y z : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (he : e ≤ 2) (hf : f ≤ 2)
    (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2)
    (ax : a = 0 ∨ x = 0) (dx : d = 0 ∨ x = 0)
    (by' : b = 0 ∨ y = 0) (ey : e = 0 ∨ y = 0)
    (cz : c = 0 ∨ z = 0) (fz : f = 0 ∨ z = 0)
    (xy : x = 0 ∨ y = 0) (xz : x = 0 ∨ z = 0) (yz : y = 0 ∨ z = 0)
    (p : legal a b f) (q : legal d e c)
    (high : 10 ≤ a+b+c+d+e+f+x+y+z) :
    a+b+c+d+e+f+x+y+z = 10 ∧
      (a+d+y+z = 0 ∨ b+e+x+z = 0 ∨ c+f+x+y = 0) := by
  have := legal_sum p ha hb hf
  have := legal_sum q hd he hc
  omega

/-- Rows on six vertices. If the outside triple is absent, equality forces
a pure row. Otherwise a row above four needs all three h-entries. -/
theorem six_row {a b c x y z t : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2)
    (ay : a = 0 ∨ y = 0) (az : a = 0 ∨ z = 0)
    (bx : b = 0 ∨ x = 0) (bz : b = 0 ∨ z = 0)
    (cx : c = 0 ∨ x = 0) (cy : c = 0 ∨ y = 0)
    (ab : legal a b t) (ac : legal a c t) (bc : legal b c t) :
    a+b+c+x+y+z ≤ 6 ∧
    (a+b+c+x+y+z = 6 → (a = 2 ∧ b = 2 ∧ c = 2 ∧ x+y+z = 0) ∨
      (a+b+c = 0 ∧ x = 2 ∧ y = 2 ∧ z = 2)) ∧
    (t ≠ 0 → 4 < a+b+c+x+y+z → x ≠ 0) := by
  refine ⟨by omega,by omega,?_⟩
  intro h
  have := legal_pair ab ha hb h
  have := legal_pair ac ha hc h
  have := legal_pair bc hb hc h
  omega

theorem six_positive {a b c x y z t : ℕ}
    (ha : a ≤ 6) (hb : b ≤ 6) (hc : c ≤ 6) (ht : t ≤ 2) (h : t ≠ 0)
    (ax : t ≠ 0 → 4 < a → x ≠ 0) (by' : t ≠ 0 → 4 < b → y ≠ 0)
    (cz : t ≠ 0 → 4 < c → z ≠ 0)
    (xy : x = 0 ∨ y = 0) (xz : x = 0 ∨ z = 0) (yz : y = 0 ∨ z = 0) :
    a+b+c+t ≤ 16 := by
  specialize ax h
  specialize by' h
  specialize cz h
  omega

end ColoredF5

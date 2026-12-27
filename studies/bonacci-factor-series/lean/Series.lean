import Init

/-! Formal series with integer coefficients. Products are Cauchy convolutions. -/

namespace Bonacci

abbrev Series := Nat → Int

def plus (f g : Series) : Series := fun n => f n + g n

def scale (a : Int) (f : Series) : Series := fun n => a * f n

def tail (f : Series) : Series := fun n => f (n+1)

def conv (f g : Series) : Series
  | 0 => f 0 * g 0
  | n+1 => f 0 * g (n+1) + conv (tail f) g n

infixl:70 " ⊛ " => conv

def unit : Series := fun n => if n = 0 then 1 else 0

def power (f : Series) : Nat → Series
  | 0 => unit
  | n+1 => power f n ⊛ f

def delay (d : Nat) (f : Series) : Series := fun n => if n < d then 0 else f (n-d)

/-- Inclusive upper bound for the support. Zero satisfies every bound. -/
def Bound (f : Series) (m : Nat) : Prop := ∀ n, m < n → f n = 0

def Poly (f : Series) : Prop := ∃ m, Bound f m

def Degree (f : Series) (d : Nat) : Prop := Bound f d ∧ f d ≠ 0

theorem conv_zero (f g : Series) : (f ⊛ g) 0 = f 0 * g 0 := by rw [conv]

theorem conv_left (f g : Series) (n : Nat) :
    (f ⊛ g) (n+1) = f 0 * g (n+1) + (tail f ⊛ g) n := by rw [conv]

theorem conv_right (f g : Series) (n : Nat) :
    (f ⊛ g) (n+1) = f (n+1) * g 0 + (f ⊛ tail g) n := by
  induction n generalizing f with
  | zero => simp only [conv, tail]; omega
  | succ n ih =>
    rw [conv_left, ih, conv_left f (tail g)]
    unfold tail
    omega

theorem conv_comm (f g : Series) : f ⊛ g = g ⊛ f := by
  funext n
  induction n generalizing f with
  | zero => simp [conv, Int.mul_comm]
  | succ n ih => rw [conv_left, conv_right, Int.mul_comm, ih]

theorem conv_plus (f g h : Series) : plus f g ⊛ h = plus (f ⊛ h) (g ⊛ h) := by
  funext n
  induction n generalizing f g with
  | zero => simp [conv, plus, Int.add_mul]
  | succ n ih =>
    change (plus f g ⊛ h) (n+1) = (f ⊛ h) (n+1) + (g ⊛ h) (n+1)
    rw [conv_left, conv_left f, conv_left g]
    change _ + (plus (tail f) (tail g) ⊛ h) n = _
    rw [ih]
    simp only [plus, Int.add_mul]
    omega

theorem conv_scale (a : Int) (f g : Series) : scale a f ⊛ g = scale a (f ⊛ g) := by
  funext n
  induction n generalizing f with
  | zero => simp [conv, scale, Int.mul_assoc]
  | succ n ih =>
    change (scale a f ⊛ g) (n+1) = a * (f ⊛ g) (n+1)
    rw [conv_left, conv_left f]
    change _ + (scale a (tail f) ⊛ g) n = _
    rw [ih]
    simp only [scale, Int.mul_add, Int.mul_assoc]

theorem conv_tail (f g : Series) : tail (f ⊛ g) = plus (scale (f 0) (tail g)) (tail f ⊛ g) := by
  funext n
  exact conv_left f g n

theorem conv_assoc (f g h : Series) : f ⊛ g ⊛ h = f ⊛ (g ⊛ h) := by
  funext n
  induction n generalizing f with
  | zero => simp [conv, Int.mul_assoc]
  | succ n ih =>
    rw [conv_left, conv_left f, conv_zero, conv_tail, conv_plus, conv_scale, conv_left g]
    change _ + (_ + (tail f ⊛ g ⊛ h) n) = _
    rw [ih]
    simp only [Int.mul_add, Int.mul_assoc, Int.add_assoc]
    rfl

theorem conv_swap (f g h : Series) : f ⊛ (g ⊛ h) = g ⊛ (f ⊛ h) := by
  rw [← conv_assoc, conv_comm f g, conv_assoc]

theorem conv_unit (f : Series) : unit ⊛ f = f := by
  funext n
  induction n generalizing f with
  | zero => simp [conv, unit]
  | succ n ih =>
    rw [conv_right, ih]
    simp [unit, tail]

theorem power_succ (f : Series) (s : Nat) : power f (s+1) = f ⊛ power f s := by
  rw [power, conv_comm]

theorem delay_zero (f : Series) : delay 0 f = f := by funext n; simp [delay]

theorem delay_add (a b : Nat) (f : Series) : delay (a+b) f = delay a (delay b f) := by
  funext n
  simp only [delay, Nat.sub_sub]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem delay_at (d n : Nat) (f : Series) : delay d f (n+d) = f n := by
  simp [delay, show ¬ n+d<d by omega]

theorem delay_plus (d : Nat) (f g : Series) : delay d (plus f g) = plus (delay d f) (delay d g) := by
  funext n
  unfold delay plus
  by_cases h : n < d <;> simp [h]

theorem conv_delay (d : Nat) (f g : Series) : delay d f ⊛ g = delay d (f ⊛ g) := by
  induction d with
  | zero => simp [delay_zero]
  | succ d ih =>
    funext n
    cases n with
    | zero => simp [conv, delay]
    | succ n =>
      have ht : tail (delay (d+1) f) = delay d f := by funext j; simp [tail, delay]
      rw [conv_left, ht, ih]
      simp [delay]

theorem delay_conv (d : Nat) (f g : Series) : f ⊛ delay d g = delay d (f ⊛ g) := by
  rw [conv_comm, conv_delay, conv_comm]

theorem bound_delay {f : Series} {m : Nat} (h : Bound f m) (d : Nat) :
    Bound (delay d f) (m+d) := by
  intro n hn
  unfold delay
  split
  · rfl
  · exact h _ (by omega)

theorem bound_plus {f g : Series} {m n : Nat} (hf : Bound f m) (hg : Bound g n) :
    Bound (plus f g) (max m n) := by
  intro j hj
  simp [plus, hf j (by omega), hg j (by omega)]

theorem bound_conv {f g : Series} {a b : Nat} (hf : Bound f a) (hg : Bound g b) :
    Bound (f ⊛ g) (a+b) := by
  induction a generalizing f with
  | zero =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [conv_left, hg (n+1) (by omega)]
      have ht : tail f = scale 0 f := by funext j; simp [tail, hf (j+1) (by omega), scale]
      rw [ht, conv_scale]
      simp [scale]
  | succ a ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have ht : Bound (tail f) a := fun j hj => hf (j+1) (by omega)
      rw [conv_left, hg (n+1) (by omega), ih ht n (by omega)]
      simp

theorem edge_conv {f g : Series} {a b : Nat} (hf : Bound f a) (hg : Bound g b) :
    (f ⊛ g) (a+b) = f a * g b := by
  induction a generalizing f with
  | zero =>
    cases b with
    | zero => exact conv_zero f g
    | succ b =>
      have ht : tail f = scale 0 f := by funext j; simp [tail, hf (j+1) (by omega), scale]
      rw [Nat.zero_add, conv_left, ht, conv_scale]
      simp [scale]
  | succ a ih =>
    have ht : Bound (tail f) a := fun j hj => hf (j+1) (by omega)
    rw [Nat.succ_add, conv_left, hg (a+b+1) (by omega), ih ht]
    simp [tail]

theorem degree_conv {f g : Series} {a b : Nat} (hf : Degree f a) (hg : Degree g b) :
    Degree (f ⊛ g) (a+b) := by
  refine ⟨bound_conv hf.1 hg.1, ?_⟩
  rw [edge_conv hf.1 hg.1]
  exact Int.mul_ne_zero hf.2 hg.2

theorem poly_conv {f g : Series} (hf : Poly f) (hg : Poly g) : Poly (f ⊛ g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, bound_conv ha hb⟩

theorem poly_plus {f g : Series} (hf : Poly f) (hg : Poly g) : Poly (plus f g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨max a b, bound_plus ha hb⟩

theorem poly_delay {f : Series} (d : Nat) (h : Poly f) : Poly (delay d f) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m+d, bound_delay hm d⟩

theorem poly_strip {f g : Series} (h : Poly (plus f g)) (hg : Poly g) : Poly f := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b, fun n hn => ?_⟩
  simpa [plus, hb n (by omega)] using ha n (by omega)

end Bonacci

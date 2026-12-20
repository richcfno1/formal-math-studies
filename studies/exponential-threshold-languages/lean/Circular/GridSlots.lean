import Circular.GridSpec
/-!
Rows are read from column A-1 down to column 0. Odd columns have fixed
slot addresses; even columns circulate through the even addresses.
A change of phase acts on 2,3,5,4 inside each group of six.
-/
namespace Grid
variable {m A h K : Nat}

def slot (h r x : Nat) : Nat :=
  if x%2 = 1 then x else (x+2*r)%(2*h)

def zone (m x : Nat) : Prop := x < 6*m ∧ 2 ≤ x%6
instance (m x : Nat) : Decidable (zone m x) := by unfold zone; infer_instance

def rank (x : Nat) : Nat := if x%6 < 4 then x%6-2 else 7-x%6

def mark (g : Clock m A K) (k x : Nat) : Nat :=
  if zone m x then 6*(x/6)+2+(rank x + g.c k (x/6))%4 else x

def color (g : Clock m A K) (h k r x : Nat) := mark g k (slot h r x)

def word (g : Clock m A K) (h i : Nat) :=
  color g h (i/A/h) (i/A%h) (A-1-i%A)

def live (g : Clock m A K) (k x : Nat) : Prop :=
  zone m x ∧ g.c (k+1) (x/6) ≠ g.c k (x/6)

theorem slot_odd {x : Nat} (o : x%2=1) (h r : Nat) : slot h r x = x := by
  simp [slot,o]

theorem slot_even {x : Nat} (e : x%2=0) (h r : Nat) :
    slot h r x = (x+2*r)%(2*h) := by simp [slot,e]

theorem slot_range (sh : Shape m A h) {r x : Nat} (hr : r < h) (hx : x < A) :
    (slot h r x < A ∨ slot h r x + 2 = 2*h) ∧ slot h r x % 2 = x%2 ∧
    (x%2 = 1 ∨ slot h r x = x+2*r ∨ slot h r x + 2*h = x+2*r) := by
  have := sh.left
  have := sh.right
  by_cases ho : x%2=1
  · rw [slot_odd ho]; omega
  rw [slot_even (by omega : x%2 = 0)]
  by_cases le : x+2*r < 2*h
  · rw [Nat.mod_eq_of_lt le]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*h ≤ x+2*r), Nat.mod_eq_of_lt (by omega : x+2*r-2*h < 2*h)]
    omega

theorem mark_info (g : Clock m A K) (k x : Nat) :
    mark g k x / 6 = x/6 ∧ (zone m (mark g k x) ↔ zone m x) := by
  unfold mark
  split <;> unfold zone at * <;> omega

theorem mark_small (g : Clock m A K) (sh : Shape m A h) (k : Nat) {x : Nat}
    (hx : x < A ∨ x+2 = 2*h) : mark g k x < A ∨ mark g k x + 2 = 2*h := by
  have := (mark_info g k x).2
  have := sh.low
  by_cases hz : zone m x
  · have := (mark_info g k x).2.mpr hz; unfold zone at *; omega
  · simpa [mark,hz] using hx

theorem word_small (g : Clock m A K) (sh : Shape m A h) (i : Nat) :
    word g h i < A ∨ word g h i + 2 = 2*h := by
  have := sh.low
  have := sh.left
  exact mark_small g sh _ (slot_range sh (Nat.mod_lt _ (by omega : 0<h))
    (by omega : A-1-i%A < A)).1

theorem word_per (g : Clock m A K) (sh : Shape m A h) (i : Nat) :
    word g h (i+A*(h*K)) = word g h i := by
  have := sh.low
  have := sh.left
  unfold word color mark
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0<A),
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0<h)]
  split
  · rename_i hz
    unfold zone at hz
    rw [g.per _ _ (by omega)]
  · rfl

theorem mark_fixed (g : Clock m A K) {k l x y : Nat}
    (eq : mark g k x = mark g l y) (hx : ¬ zone m x) : x = y := by
  have hy : ¬zone m y := by
    rw [← (mark_info g l y).2, ← eq, (mark_info g k x).2]; exact hx
  simpa [mark,hx,hy] using eq

theorem mark_same (g : Clock m A K) {k l x : Nat} (hz : zone m x)
    (eq : mark g k x = mark g l x) : g.c k (x/6) = g.c l (x/6) := by
  have hx : x/6 < m := by unfold zone at hz; omega
  have := g.small k _ hx
  have := g.small l _ hx
  simp only [mark,ite_eq_left hz] at eq
  omega

theorem mark_inj (g : Clock m A K) {k x y : Nat} (eq : mark g k x = mark g k y) :
    x = y := by
  by_cases hz : zone m x
  · have hy := (mark_info g k y).2.mp (eq ▸ (mark_info g k x).2.mpr hz)
    have div := (mark_info g k x).1.symm.trans ((congrArg (· / 6) eq).trans (mark_info g k y).1)
    simp only [mark, ite_eq_left hz, ite_eq_left hy,div] at eq
    unfold zone at *
    unfold rank at eq
    split at eq <;> split at eq <;> omega
  exact mark_fixed g eq hz

def jumps (x y : Nat) : Prop :=
  (y%6=2 ∧ x=y+1) ∨ (y%6=3 ∧ x=y+2) ∨
  (y%6=4 ∧ x+2=y) ∨ (y%6=5 ∧ x+1=y)

theorem transition (g : Clock m A K) {k x y : Nat}
    (eq : mark g k x = mark g (k+1) y) :
    (x = y ∧ ¬live g k y) ∨ (jumps x y ∧ live g k y) := by
  by_cases hz : zone m y
  · have hx := (mark_info g k x).2.mp (eq.symm ▸ (mark_info g (k+1) y).2.mpr hz)
    have div := (mark_info g k x).1.symm.trans ((congrArg (· / 6) eq).trans (mark_info g (k+1) y).1)
    rcases g.step k (y/6) (by unfold zone at hz; omega) with stay | step
    · left
      have e : mark g (k+1) y = mark g k y := by simp [mark,stay]
      exact ⟨mark_inj g (eq.trans e), fun bad => bad.2 stay⟩
    · right
      refine ⟨?_, hz, by omega⟩
      simp only [mark, ite_eq_left hx, ite_eq_left hz, div, step, Nat.add_mod_mod] at eq
      unfold jumps
      unfold zone at *
      unfold rank at eq
      split at eq <;> split at eq <;> omega
  exact .inl ⟨(mark_fixed g eq.symm hz).symm, fun hc => hz hc.1⟩

end Grid

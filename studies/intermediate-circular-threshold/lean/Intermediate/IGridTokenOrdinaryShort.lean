import Intermediate.IGridTokenOrdinaryBase
import Circular.GridAligned
import Circular.GridOff

/-!
A comparison at distance less than 10A of length at most ten meets
at most two successive batches. Repeat that single transition to form
a four-periodic auxiliary clock and apply the earlier short-period lemmas.
-/
namespace IGrid
variable {m A h B k D : Nat} {α : Type} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
namespace Regular

variable (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h) (hb : B=A*h)

def toy (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h)
    (a : Nat) : Grid.Clock m A 4 where
  c i x := if mask a x then i%4 else 0
  per i x _ := by simp
  small i x _ := by split <;> omega
  step i x _ := by
    by_cases e : mask a x = true
    · right; simp [e]
    · left; simp [e]
  first i := by simp [G.evens a 0 (by have := sh.min;omega) (by decide)]
  next i x hx := by
    by_cases e : x%2=0
    · left;rw [ite_eq_left (G.evens _ _ (by omega) e),ite_eq_left (G.evens _ _ (by omega) e)]
      omega
    · right;rw [ite_eq_left (G.evens _ _ hx (by omega)),ite_eq_left (G.evens _ _ hx (by omega))]
      omega
  avoid i d hd lt eq := by
    have he := eq 0 (by omega) 0 (by have := sh.min;omega)
    rw [ite_eq_left (G.evens _ _ (by have := sh.min;omega) (by decide)),
      ite_eq_left (G.evens _ _ (by have := sh.min;omega) (by decide))] at he
    omega

/-- The earlier clock labels active slots by their rank in the four-cycle.
Undo that numbering by exchanging residues 4 and 5. -/
def swap45 (m x : Nat) : Nat :=
  if x < 6*m then if x%6=4 then x+1 else if x%6=5 then x-1 else x else x

theorem invol (m x : Nat) : swap45 m (swap45 m x) = x := by
  unfold swap45
  repeat' first | omega | split

include G sh in
theorem toy_mark (a v b : Nat) (lt : b < 2) :
    swap45 m (min A (Grid.mark (G.toy sh a) b v)) =
      if b = 1 ∧ mask a (min A v / 6) = true then spin m (min A v) else min A v := by
  have := sh.low
  by_cases ge : 6*m ≤ v
  · rw [Grid.mark,ite_eq_right (by unfold Grid.zone;omega),spin,
      ite_eq_right (by omega : ¬ min A v < 6*m),ite_self,swap45,
      ite_eq_right (by omega : ¬ min A v < 6*m)]
  rw [Nat.min_eq_right (by omega : v ≤ A)]
  simp only [Grid.mark,Grid.zone,toy,Grid.rank,spin]
  have rem := Nat.div_add_mod v 6
  have hr : v%6=0 ∨ v%6=1 ∨ v%6=2 ∨ v%6=3 ∨ v%6=4 ∨ v%6=5 := by omega
  have hb : b=0 ∨ b=1 := by omega
  have hv : v < 6*m := by omega
  cases mask a (v/6) <;> rcases hb with rfl | rfl <;>
    rcases hr with h|h|h|h|h|h <;> simp [hv,h,swap45]
  all_goals repeat' first | omega | split

include G sh hb in
theorem toy_word (a r : Nat) (lo : k ≤ a) (hi : B*a+r < (k+D+1)*B) (lt : r<2*B) :
    regularWord P A h (B*a+r) = P a (swap45 m (min A (Grid.word (G.toy sh a) h r))) := by
  have := sh.low
  have := sh.left
  have hA : 0<A := by omega
  have hh : 0<h := by omega
  have bp : 0<B := hb.symm ▸ Nat.mul_pos hA hh
  have eq : (B*a+r)/A/h = a+r/B := by
    rw [Nat.div_div_eq_div_mul,←hb,Nat.mul_add_div bp]
  have row : (B*a+r)/A%h = r/A%h := by
    rw [hb,Nat.mul_assoc,Nat.mul_add_div hA,Nat.mul_add_mod]
  have col : (B*a+r)%A = r%A := by rw [hb,Nat.mul_assoc,Nat.mul_add_mod]
  have bound : r/B < 2 := (Nat.div_lt_iff_lt_mul bp).mpr lt
  have endpt := (Nat.div_lt_iff_lt_mul bp).mpr hi
  rw [Nat.mul_add_div bp] at endpt
  rw [regularWord,eq,row,col,Grid.word,Grid.color,Nat.div_div_eq_div_mul,←hb,
    G.toy_mark sh _ _ _ bound]
  by_cases first : r/B=0
  · simp [first,slot]
  have nn := Nat.zero_le (r/B)
  rw [show r/B=1 by omega,slot,G.step _ _ lo (by omega) (Nat.min_le_left _ _)]
  simp

include G sh hb in
theorem toy_match (i p : Nat) (sm : p < 10*A) (lo : k*B ≤ i)
    (hi : i+p+(p/A+1) ≤ (k+D+1)*B)
    (e : ∀ j, j < p/A+1 → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    Grid.Matches (G.toy sh (i/B)) h (i%B) p (p/A+1) := by
  have := sh.low
  have := sh.min
  have := sh.left
  have hA : 0<A := by omega
  have hh : 14 ≤ h := by omega
  have hb' : 14*A ≤ B := by rw [hb,Nat.mul_comm 14]; exact Nat.mul_le_mul_left A hh
  have bp : 0<B := by omega
  have hd : p/A < 10 := (Nat.div_lt_iff_lt_mul hA).mpr sm
  have below := (Nat.le_div_iff_mul_le bp).mpr lo
  have base := Nat.div_add_mod i B
  have ri := Nat.mod_lt i bp
  intro j hj
  have pair := e j hj
  rw [show i+j=B*(i/B)+(i%B+j) by omega,show i+p+j=B*(i/B)+(i%B+p+j) by omega,
    G.toy_word sh hb _ _ below (by omega) (by omega),
    G.toy_word sh hb _ _ below (by omega) (by omega)] at pair
  have bound (x : Nat) : swap45 m (min A x) ≤ A := by
    unfold swap45
    repeat' first | omega | split
  have hpair := G.inj _ _ _ (bound _) (bound _) pair
  have same := congrArg (swap45 m) hpair
  rw [invol,invol] at same
  exact unclamp (Grid.word_small _ sh _) (Grid.word_small _ sh _) same

end Regular

theorem regular_small (G : Regular m A h B P mask k D) (sh : Grid.Shape m A h)
    (hb : B=A*h) (i p : Nat) (hp : 0<p) (sm : p < 10*A)
    (lo : k*B≤i) (hi : i+p+(p/A+1) ≤ (k+D+1)*B)
    (e : ∀ j, j < p/A+1 → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    False := by
  have := sh.low
  have := sh.min
  have := sh.left
  have ha : 0<A := by omega
  have hh : 14≤h := by omega
  have hd : p/A < 10 := (Nat.div_lt_iff_lt_mul ha).mpr sm
  have pair := G.toy_match sh hb i p sm lo hi e
  have decomp := Nat.div_add_mod p A
  by_cases same : p%A=0
  · rw [same,Nat.add_zero] at decomp
    have hpos : 0 < p/A := by
      have := Nat.zero_le (p/A)
      by_cases zero : p/A = 0
      · rw [zero,Nat.mul_zero] at decomp; omega
      omega
    have match' : Grid.Matches (G.toy sh (i/B)) h (i%B) (A*(p/A)) (p/A+1) := by
      rw [decomp]; exact pair
    have hdiv := Grid.aligned _ sh _ _ hpos match'
    have := Nat.le_of_dvd hpos hdiv
    omega
  by_cases big : 6 ≤ p/A
  · have hdiv := G.colDiv sh hb i p lo (by omega) (fun j hj => e _ (by omega))
    exact same (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  apply Grid.off (G.toy sh (i/B)) sh (i%B) (p/A) (p%A)
    (by omega) (Nat.mod_lt _ ha) (by omega)
  rw [decomp]
  exact pair

end IGrid

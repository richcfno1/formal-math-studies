import Intermediate.IGridMarkers
import Intermediate.IGridScheduleMiniSpec

/-! A version of the ordinary comparison lemmas for flexible even
groups. Only group zero and the absence of adjacent pauses are needed
to construct the auxiliary clock. -/
namespace IGrid
variable {α : Type}

structure MiniRegular (m A h B : Nat) (P : Nat → Nat → α)
    (mask : Nat → Nat → Bool) (k D : Nat) : Prop where
  inj : ∀ u x y, x≤A → y≤A → P u x=P u y → x=y
  step : ∀ u x, k ≤ u → u < k+D → x≤A →
    P (u+1) x=P u (if mask u (x/6) then spin m x else x)
  first : ∀ k, mask k 0=true
  next : ∀ k u, u+1<m → mask k u=true ∨ mask k (u+1)=true

namespace MiniRegular
open Regular
variable {m A h B k D : Nat} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}
variable (G : MiniRegular m A h B P mask k D) (sh : Grid.Shape m A h) (hb : B=A*h)

private theorem fixed_spin {x : Nat} (hx : ¬ Grid.zone m x) : spin m x=x := by
  unfold Grid.zone at hx
  unfold spin
  repeat' first | omega | split

include G in
theorem fixed {a b x y : Nat} (lo : k ≤ a) (ab : a ≤ b) (hi : b ≤ k+D)
    (hx : x ≤ A) (hy : y ≤ A) (hz : ¬Grid.zone m x) (e : P a x=P b y) : x=y := by
  have keep (d : Nat) (hd : a+d ≤ k+D) : P (a+d) x = P a x := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [←Nat.add_assoc,G.step _ _ (by omega) (by omega) hx,fixed_spin hz,ite_self]
      exact ih (by omega)
  have same := keep (b-a) (by omega)
  rw [Nat.add_sub_of_le ab] at same
  exact G.inj b _ _ hx hy (same.trans e)

include G sh hb in
theorem fixedRead {x y : Nat} (lo : k*B ≤ x) (le : x ≤ y)
    (hi : y < (k+D+1)*B) (hz : ¬ Grid.zone m (addr A h x))
    (eq : regularWord P A h x = regularWord P A h y) : addr A h x = addr A h y := by
  have := sh.low
  have := sh.left
  have hA : 0<A := by omega
  have hh : 0<h := by omega
  have hB : 0<B := hb.symm ▸ Nat.mul_pos hA hh
  have lower := (Nat.le_div_iff_mul_le hB).mpr lo
  have upper := (Nat.div_lt_iff_lt_mul hB).mpr hi
  change P (x/A/h) (min A (addr A h x)) = P (y/A/h) (min A (addr A h y)) at eq
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←hb] at eq
  have hm : ¬ Grid.zone m (min A (addr A h x)) := by unfold Grid.zone at *;omega
  exact unclamp
    (Grid.slot_range sh (Nat.mod_lt _ hh) (Grid.col_lt x hA)).1
    (Grid.slot_range sh (Nat.mod_lt _ hh) (Grid.col_lt y hA)).1
    (G.fixed lower (Nat.div_le_div_right le) (by omega)
      (Nat.min_le_left _ _) (Nat.min_le_left _ _) hm eq)

include G sh hb in
theorem colDiv (i p : Nat) (lo : k*B ≤ i) (hi : i+p+7 ≤ (k+D+1)*B)
    (e : ∀ j, j < 7 → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    A ∣ p := by
  have := sh.low
  have := sh.left
  obtain ⟨j,hj,odd,hz⟩ := fixedOdd sh i
  have eq := e j (by omega)
  rw [Nat.add_right_comm] at eq
  have fixedL : addr A h (i+j) = Grid.col A (i+j) := Grid.slot_odd odd _ _
  have he := G.fixedRead sh hb (by omega) (by omega) (by omega) (by rwa [fixedL]) eq
  rw [fixedL] at he
  have par := (Grid.slot_range sh (Nat.mod_lt ((i+j+p)/A) (by omega : 0<h))
    (Grid.col_lt (i+j+p) (by omega : 0<A))).2.1
  change addr A h (i+j+p)%2 = _ at par
  have fixedR : addr A h (i+j+p) = Grid.col A (i+j+p) := Grid.slot_odd (by omega) _ _
  apply divide (a:=i+j)
  have := Nat.mod_lt (i+j) (by omega : 0<A)
  have := Nat.mod_lt (i+j+p) (by omega : 0<A)
  unfold Grid.col at *
  omega

def toy (G : MiniRegular m A h B P mask k D) (sh : Grid.Shape m A h)
    (a : Nat) : Grid.Clock m A 4 where
  c i x := if mask a x then i%4 else 0
  per i x _ := by simp
  small i x _ := by split <;> omega
  step i x _ := by
    by_cases e : mask a x = true
    · right; simp [e]
    · left; simp [e]
  first i := by simp [G.first]
  next i x hx := by
    rcases G.next a x hx with e|e
    · left;rw [ite_eq_left e,ite_eq_left e];omega
    · right;rw [ite_eq_left e,ite_eq_left e];omega
  avoid i d hd lt eq := by
    have he := eq 0 (by omega) 0 (by have := sh.min;omega)
    rw [ite_eq_left (G.first _),ite_eq_left (G.first _)] at he
    omega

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

end MiniRegular

variable {m A h B k D : Nat} {P : Nat → Nat → α} {mask : Nat → Nat → Bool}

theorem mini_small (G : MiniRegular m A h B P mask k D) (sh : Grid.Shape m A h)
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

theorem mini_align (G : MiniRegular m A h B P mask k D) (sh : Grid.Shape m A h)
    (hb : B=A*h) (i p : Nat) (hp : 0<p)
    (lo : k*B≤i) (hi : i+p+11 ≤ (k+D+1)*B)
    (e : ∀ j, j < 11 → regularWord P A h (i+j) = regularWord P A h (i+p+j)) :
    B ∣ p := by
  have := sh.low
  have := sh.left
  have hA : 0<A := by omega
  have hh : 0<h := by omega
  obtain ⟨d,hd⟩ := G.colDiv sh hb i p lo (by omega) (fun j hj => e j (by omega))
  obtain ⟨j,hj,even,hz⟩ := Regular.fixedEven sh i
  have pair := e j hj
  rw [Nat.add_right_comm] at pair
  have slots := G.fixedRead sh hb (by omega) (by omega) (by omega) hz pair
  rw [hd,Regular.addr,Regular.addr,Grid.shift_col,Nat.add_mul_div_left _ _ hA] at slots
  have col := Grid.col_lt (i+j) hA
  have h1 := (Grid.slot_range sh (Nat.mod_lt ((i+j)/A) hh) col).2.2
  have h2 := (Grid.slot_range sh (Nat.mod_lt ((i+j)/A+d) hh) col).2.2
  have r1 := Nat.mod_lt ((i+j)/A) hh
  have r2 := Nat.mod_lt ((i+j)/A+d) hh
  have rows : (i+j)/A%h = ((i+j)/A+d)%h := by omega
  rw [hb,hd]
  exact Nat.mul_dvd_mul_left A (Regular.divide rows)

end IGrid

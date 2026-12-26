import CylBlocks

/-!
# Discrete convex order with integer multiplicities

A positive component of the difference of integrated counting functions
can be lowered by one. Its external endpoints are guaranteed to carry
parts. The new multiplicities are therefore nonnegative throughout.
-/

namespace Cylinder
open Finset
noncomputable section

def pot (N : ℕ) (w : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ d ∈ range (N+1), (t-d) * w d

def Above (N : ℕ) (m l : ℕ → ℕ) : Prop :=
  (∀ t, pot N l t ≤ pot N m t) ∧ (∀ t, N ≤ t → pot N l t = pot N m t)

def cost (N : ℕ) (w : ℕ → ℕ) : ℕ := ∑ t ∈ range (N+1), pot N w t

variable {N a b : ℕ} {m l : ℕ → ℕ}

theorem pot_zero (N : ℕ) (w : ℕ → ℕ) : pot N w 0 = 0 := by simp [pot]

theorem curvature (w : ℕ → ℕ) (ha : a ≤ N) :
    pot N w (a+1) + pot N w (a-1) = 2 * pot N w a + w a := by
  have h (d : ℕ) : (a+1-d) * w d + (a-1-d) * w d =
      2 * ((a-d)*w d) + if d = a then w d else 0 := by
    by_cases h : d = a
    · subst d
      simp [show a-1-a = 0 by omega]
    rw [ite_eq_right h, add_zero, ← add_mul, ← mul_assoc]
    congr 1
    omega
  unfold pot
  rw [← sum_add_distrib]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_range, Nat.lt_succ_of_le ha, ite_true, mul_sum]

theorem pot_add (w : ℕ → ℕ) (ha : a ≤ N) (t : ℕ) :
    pot N (add w a) t = pot N w t + (t-a) := by
  simp only [pot, add, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
    sum_ite_eq', mem_range, Nat.lt_succ_of_le ha, ite_true]

theorem pot_shift (w : ℕ → ℕ) (hab : a < b) (hb : b < N) (t : ℕ) :
    pot N (pair w a (b+1)) t = pot N (pair w (a+1) b) t +
      if a < t ∧ t ≤ b then 1 else 0 := by
  rw [pair, pair, pot_add _ hb, pot_add _ (show a ≤ N by omega),
    pot_add _ hb.le, pot_add _ (show a+1 ≤ N by omega)]
  split <;> omega

theorem endpoints (h : Above N m l) (ht : ∃ t, pot N l t < pot N m t) :
    ∃ a b : ℕ, a < b ∧ b < N ∧ 0 < m a ∧ 0 < m (b+1) ∧
      (∀ t, pot N l t < pot N m t → a+1 ≤ t) ∧
      ∀ t, a < t → t ≤ b → pot N l t < pot N m t := by
  let v := Nat.find ht
  have hv : pot N l v < pot N m v := Nat.find_spec ht
  have hv0 : v ≠ 0 := by intro he; simp [he, pot_zero] at hv
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hv0
  have hvN : v < N := by
    by_contra! hN
    exact hv.ne (h.2 _ hN)
  have hex : ∃ y, v < y ∧ pot N l y = pot N m y := ⟨N, hvN, h.2 _ le_rfl⟩
  let y := Nat.find hex
  have hy : v < y ∧ pot N l y = pot N m y := Nat.find_spec hex
  have hyN : y ≤ N := Nat.find_min' hex ⟨hvN, h.2 _ le_rfl⟩
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  have hseg : ∀ t, a < t → t ≤ b → pot N l t < pot N m t := by
    intro t hat htb
    rcases eq_or_lt_of_le (show v ≤ t by omega) with he | hlt
    · exact he ▸ hv
    exact lt_of_le_of_ne (h.1 t) fun he =>
      Nat.find_min hex (show t < y by omega) ⟨hlt, he⟩
  have hmin : ∀ t, pot N l t < pot N m t → a+1 ≤ t := by
    intro t he
    have hx : v ≤ t := Nat.find_min' ht he
    omega
  refine ⟨a,b,by omega,by omega,?_,?_,hmin,hseg⟩
  · have he : pot N l a = pot N m a :=
      le_antisymm (h.1 a) (le_of_not_gt (Nat.find_min ht (show a < v by omega)))
    have hs := hseg (a+1) (by omega) (by omega)
    have := h.1 (a-1)
    have hm := curvature m (show a ≤ N by omega)
    have hl := curvature l (show a ≤ N by omega)
    omega
  · have hs := hseg b (by omega) le_rfl
    have := h.1 (b+1+1)
    have hm := curvature m (show b+1 ≤ N by omega)
    have hl := curvature l (show b+1 ≤ N by omega)
    rw [Nat.add_sub_cancel] at hm hl
    rw [hb, Nat.succ_eq_add_one] at hy
    omega

theorem reduce (h : Above N m l) (hm : m 0 = 0)
    (ht : ∃ t, pot N l t < pot N m t) (hl : 2 ≤ l 1) :
    ∃ w, Above N w l ∧ w 0 = 0 ∧ cost N w < cost N m ∧
      ∃ a b r, 0 < a ∧ a < b ∧ b < N ∧ 2 ≤ r 1 ∧ m = pair r a (b+1) ∧
        w = pair r (a+1) b ∧ ∀ t, pot N l t < pot N m t → a+1 ≤ t := by
  obtain ⟨a,b,hab,hb,hma,hmb,hmin,hs⟩ := endpoints h ht
  have ha : 0 < a := by by_contra! he; rw [show a = 0 by omega,hm] at hma; omega
  obtain ⟨v,rfl⟩ := peel hmb
  have hva : 0 < v a := by simpa [add, show a ≠ b+1 by omega] using hma
  obtain ⟨r,rfl⟩ := peel hva
  let w := pair r (a+1) b
  have h' (t : ℕ) : pot N (pair r a (b+1)) t = pot N w t +
      if a < t ∧ t ≤ b then 1 else 0 := pot_shift r hab hb t
  have hnew : Above N w l := by
    constructor
    · intro t
      have he := h' t
      have hle := h.1 t
      change pot N l t ≤ pot N (pair r a (b+1)) t at hle
      split at he
      · next hp => have := hs t hp.1 hp.2; unfold pair at he; omega
      · omega
    · intro t ht
      refine (h.2 t ht).trans ?_
      rw [show add (add r a) (b+1) = pair r a (b+1) from rfl, h',
        ite_eq_right (show ¬(a < t ∧ t ≤ b) by omega), add_zero]
  have hzero : w 0 = 0 := by
    simp [w, pair, add, ha.ne, (show 0 ≠ b by omega)] at hm ⊢
    exact hm
  refine ⟨w, hnew, hzero, ?_, ?_⟩
  · unfold cost
    apply sum_lt_sum
    · intro t _
      exact le_trans (Nat.le_add_right _ _) (h' t).ge
    · refine ⟨b,mem_range.mpr (by omega),?_⟩
      have he := h' b
      rw [ite_eq_left ⟨hab,le_rfl⟩] at he
      exact lt_of_lt_of_eq (Nat.lt_succ_self _) he.symm
  · have hpot := hnew.1 2
    have hw := curvature w (show 1 ≤ N by omega)
    have hx := curvature l (show 1 ≤ N by omega)
    have hw0 := curvature w (Nat.zero_le N)
    have hx0 := curvature l (Nat.zero_le N)
    simp only [pot_zero, Nat.reduceAdd, Nat.reduceSub, zero_add, mul_zero, hzero] at hw hx hw0 hx0
    have h1 : 2 ≤ w 1 := by omega
    have hr : 2 ≤ r 1 := by simpa [w,pair,add,ha.ne',show 1 ≠ b by omega] using h1
    exact ⟨a,b,r,ha,hab,hb,hr,rfl,rfl,hmin⟩

theorem pot_injective (he : ∀ t, pot N l t = pot N m t) (d : ℕ) (hd : d ≤ N) :
    l d = m d := by
  have hl := curvature l hd
  simp only [he] at hl
  exact Nat.add_left_cancel (hl.symm.trans (curvature m hd))

theorem euler_congr (L : ℕ) (h : ∀ d ≤ N, m d = l d) : euler N L m = euler N L l := by
  refine prod_congr rfl fun d hd => ?_
  rw [h d (Nat.le_of_lt_succ (mem_range.mp hd))]

theorem compare_two (h : Above N m l) (hm : m 0 = 0) (hl : 2 ≤ l 1) (L : ℕ) :
    Cone (euler N L m - euler N L l) := by
  induction m using WellFounded.induction (measure (cost N)).wf with
  | h m ih =>
    by_cases ht : ∃ t, pot N l t < pot N m t
    · obtain ⟨w, hw, hw0, hwc, a, b, r, ha, hab, hb, hr, he, hv, _⟩ := reduce h hm ht hl
      have hstep : Cone (euler N L m - euler N L w) := by
        rw [he,hv]
        exact grant_cone (euler_shift L r hr ha hab hb)
      simpa only [sub_add_sub_cancel] using cone_add hstep (ih w hwc hw hw0)
    · push Not at ht
      have he := pot_injective (fun t => le_antisymm (h.1 t) (ht t))
      have he' (d : ℕ) (hd : d ≤ N) := (he d hd).symm
      rw [euler_congr L he', sub_self]
      exact cone_zero

/-- The exceptional first move when the lower spectrum has one
unit part and two parts of size two. -/
theorem compare_one (h : Above N m l) (hm : m 0 = 0) (hl : l 0 = 0)
    (hl1 : l 1 = 1) (hl2 : 2 ≤ l 2) (hm1 : 2 ≤ m 1) (hn : 3 ≤ N) (L : ℕ) :
    Grant 1 2 (euler N L m - euler N L l) := by
  obtain ⟨v,rfl⟩ := peel (show 0 < l 2 by omega)
  obtain ⟨w,rfl⟩ := peel (show 0 < v 2 by simp [add] at hl2; omega)
  have hw1 : w 1 = 1 := by simpa [add] using hl1
  have hnew : Above N m (pair w 1 3) := by
    have hs (t : ℕ) := pot_shift w (show 1 < 2 by decide) (show 2 < N by omega) t
    have hp (f : ℕ → ℕ) (h0 : f 0 = 0) : pot N f 2 = f 1 := by
      have ha := curvature f (Nat.zero_le N)
      have hb := curvature f (show 1 ≤ N by omega)
      simp only [pot_zero, Nat.reduceAdd, Nat.reduceSub, zero_add, mul_zero, h0] at ha hb
      omega
    have hswap (t : ℕ) (ht : t ≠ 2) : pot N (pair w 1 3) t = pot N (pair w 2 2) t := by
      rw [hs t, ite_eq_right (show ¬ (1 < t ∧ t ≤ 2) by omega), add_zero]
    constructor
    · intro t
      by_cases ht : t = 2
      · subst t
        rw [hs, hp (pair w (1+1) 2) hl, hp _ hm, ite_eq_left (by decide)]
        change (add (add w 2) 2 1) + 1 ≤ _
        rw [hl1]
        exact hm1
      rw [hswap t ht]
      exact h.1 t
    · intro t ht
      rw [hswap t (by omega)]
      exact h.2 t ht
  have hcmp := compare_two hnew hm (by simp [pair,add,hw1]) L
  have hw := grant_add (euler_seed L w (by omega) hn) hcmp
  rw [add_comm, sub_add_sub_cancel] at hw
  exact hw

end
end Cylinder

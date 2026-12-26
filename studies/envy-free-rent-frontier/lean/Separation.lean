import Gaps

/-! A strict supporting price on the 1/n grid characterizes the absence of
nontrivial blocks. The construction sums all closed columns. -/
namespace Rent
open Finset

variable {V : Type} {W : V → V → ℤ} {q : ℤ}

def Strict (W : V → V → ℤ) (q : ℤ) (p : V → ℤ) : Prop :=
  ∀ i j, i ≠ j → p i - p j < q * W i j

theorem via_strict {p : V → ℤ} (hp : Strict W q p) (hq : 0 < q)
    (hn : ∀ i, 0 ≤ W i i) (k : V) : Strict (via W k) q p := by
  intro i j hne
  have hij := hp i j hne
  have hkk := mul_nonneg hq.le (hn k)
  have h : p i - p j < q * (W i k + W k j) := by
    rw [mul_add]
    by_cases hi : i = k
    · subst i
      omega
    by_cases hj : k = j
    · subst j
      omega
    have := hp i k hi
    have := hp k j hj
    omega
  unfold via
  rcases le_total (W i j) (W i k + W k j) with hl | hl
  · rwa [min_eq_left hl]
  · rwa [min_eq_right hl]

theorem sweep_strict {p : V → ℤ} (hp : Strict W q p) (hq : 0 < q)
    (L : List V) (hn : ∀ i, 0 ≤ sweep W L i i) : Strict (sweep W L) q p := by
  induction L with
  | nil => exact hp
  | cons k ks ih =>
    have hm (i : V) : 0 ≤ sweep W ks i i := (hn i).trans (min_le_left _ _)
    exact via_strict (ih hm) hq hm k

variable [Fintype V]

theorem singleton_iff (hc : Closed W) :
    Bounded W 1 ↔ ∀ i j, i ≠ j → 0 < W i j + W j i := by
  classical
  constructor
  · intro hb i j hij
    have hn : ¬ Tied W i j := fun h =>
      hij (card_le_one.mp (hb i) i (mem_self hc i) j (mem_block.mpr h))
    exact lt_of_le_of_ne (roundtrip hc i j) fun he => hn he.symm
  · intro h i
    exact card_le_one.mpr (fun j hj k hk => by
      have hji : i = j := by
        by_contra hn
        exact (h i j hn).ne' (mem_block.mp hj)
      have hki : i = k := by
        by_contra hn
        exact (h i k hn).ne' (mem_block.mp hk)
      exact hji.symm.trans hki)

theorem strict_grid (hc : Closed W) (hb : Bounded W 1) :
    Strict W (Fintype.card V) (fun i => ∑ k, W i k) := by
  intro i j hij
  have hs : ∑ k, (W i k - W j k) < ∑ _ : V, W i j := by
    refine sum_lt_sum (fun k _ => column hc k i j) ⟨i,mem_univ i,?_⟩
    have := (singleton_iff hc).mp hb i j hij
    rw [hc.1]
    omega
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] using hs

theorem strict_bounded (hc : Closed W) (hq : 0 < q) {p : V → ℤ} (hp : Strict W q p) :
    Bounded W 1 := by
  apply (singleton_iff hc).mpr
  intro i j hij
  have h : 0 < q * (W i j + W j i) := by
    rw [mul_add]
    have := hp i j hij
    have := hp j i (Ne.symm hij)
    omega
  exact pos_of_mul_pos_right h hq.le

theorem gaps_close {K : ℕ} : GapsAtMost W K ↔ GapsAtMost (close W) K := by
  simp only [GapsAtMost, close_iff]

variable [Nonempty V]

theorem grid_iff (hz : ∀ i, W i i = 0) (hn : ∀ i, 0 ≤ close W i i) :
    GapsAtMost W 1 ↔ ∃ p, Strict W (Fintype.card V) p := by
  have hc := close_valid hz hn
  rw [gaps_close, gaps_iff hc]
  have hq : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · intro hb
    exact ⟨_,fun i j hij => lt_of_lt_of_le (strict_grid hc hb i j hij)
      (mul_le_mul_of_nonneg_left (close_le W i j) hq.le)⟩
  · rintro ⟨p,hp⟩
    exact strict_bounded hc hq (sweep_strict hp hq _ hn)

theorem exact_target (hc : Closed W) (hb : Bounded W 1) (l u : V → ℤ) (T : ℤ) :
    (∃ x, Supports W x ∧ Inside l u x ∧ total x = T) ↔
    liftFloor W l ≤ u ∧ total (liftFloor W l) ≤ T ∧ T ≤ total (lowerCap W u) := by
  constructor
  · rintro ⟨x,hx,⟨hl,hu⟩,rfl⟩
    have hf := least_above hx hl
    exact ⟨hf.trans hu,total_mono hf,total_mono (greatest_below hx hu)⟩
  · rintro ⟨h,hl,hu⟩
    rcases hl.eq_or_lt with he | ht
    · exact ⟨_,floor_support hc l,⟨floor_above hc l,h⟩,he⟩
    obtain ⟨a,b,i,hfa,hab,hbu,_,hs,ha,hb',he⟩ :=
      bracket hc (cap_support hc u) T hu (floor_support hc l) (endpoints hc h) ht
    have := hb i
    exact ⟨_,hs,⟨(floor_above hc l).trans (hfa.trans hab),hbu.trans (cap_below hc u)⟩,by omega⟩

end Rent

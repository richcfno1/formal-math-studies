import Play
import Rank
import Mathlib.Data.Finset.Prod

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

def col (n : ℕ) (p : Cell) := n + p.1 - p.2

def tri (n j : ℕ) : Board :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun p => j ≤ level p ∧ level p < n

def board (n x : ℕ) : Board :=
  (tri n 0).filter fun p => rank x (col n p) ≤ p.1

abbrev Valid (n x : ℕ) := Good (2*n) n x

variable {n j x i y : ℕ} {p q : Cell}

theorem mem_tri : p ∈ tri n j ↔ j ≤ level p ∧ level p < n := by
  rw [tri,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range]
  unfold level
  omega

theorem mem_board : p ∈ board n x ↔ level p < n ∧ rank x (col n p) ≤ p.1 := by
  simp only [board,Finset.mem_filter,mem_tri,Nat.zero_le,true_and]

theorem col_bounds (hp : level p < n) : 1 ≤ col n p ∧ col n p+1 ≤ 2*n := by
  unfold level at hp; unfold col; omega

theorem lower_right {a b : ℕ} (hp : (a,b) ∈ board n x) (h : a+b+1 < n) :
    (a+1,b) ∈ board n x := by
  rw [mem_board] at hp ⊢
  simp only [level,col] at hp ⊢
  have := rank_bound x (show n+a-b ≤ n+(a+1)-b by omega)
  omega

theorem lower_left {a b : ℕ} (hp : (a,b) ∈ board n x) (h : a+b+1 < n) :
    (a,b+1) ∈ board n x := by
  rw [mem_board] at hp ⊢
  simp only [level,col] at hp ⊢
  have := rank_bound x (show n+a-(b+1) ≤ n+a-b by omega)
  omega

theorem corner_of_source (hx : Valid n x) (h : Source (board n x) p) :
    Peak x (col n p - 1) ∧ rank x (col n p) = p.1 := by
  obtain ⟨hp,h0⟩ := mem_board.mp h.1
  obtain ⟨hl,hu⟩ := col_bounds hp
  have a : p.1 ≤ rank x (col n p - 1) := by
    apply Nat.le_of_not_lt; intro hb
    apply h.2 (p.1-1,p.2)
    · rw [mem_board]
      unfold level col at *
      simp only
      rw [show n+(p.1-1)-p.2 = n+p.1-p.2-1 by omega]
      omega
    exact Or.inl (by change p = (p.1-1+1,p.2); rw [Nat.sub_add_cancel (by omega)])
  have b : p.1 < rank x (col n p + 1) := by
    by_cases e : p.2 = 0
    · have hb := rank_bound x hu
      have he := hx.2.1
      unfold col at *
      omega
    apply Nat.lt_of_not_ge; intro hb
    apply h.2 (p.1,p.2-1)
    · rw [mem_board]
      unfold level col at *
      simp only
      rw [show n+p.1-(p.2-1) = n+p.1-p.2+1 by omega]
      omega
    exact Or.inr (by change p = (p.1,p.2-1+1); rw [Nat.sub_add_cancel (by omega)])
  have he : rank x (col n p) = rank x (col n p-1) + (x.testBit (col n p-1)).toNat := by
    conv => lhs; rw [← Nat.sub_add_cancel hl, rank]
  rw [rank] at b
  unfold Peak
  rw [Nat.sub_add_cancel hl]
  cases e : x.testBit (col n p-1) <;> cases f : x.testBit (col n p) <;>
    simp [e,f] at he b ⊢ <;> omega

theorem source_of_corner (hp : level p < n) (he : col n p = i+1)
    (ha : rank x (i+1) = p.1) (h : Peak x i) : Source (board n x) p := by
  refine ⟨mem_board.mpr ⟨hp,by rw [he,ha]⟩,?_⟩
  intro u hu hu'
  have hm := (mem_board.mp hu).2
  have h₀ : rank x i = p.1 := by simpa [rank,h.1] using ha
  have h₁ : rank x (i+1+1) = p.1+1 := by rw [rank,ha,h.2]; rfl
  unfold level at hp
  unfold col at he hm
  rcases hu' with rfl|rfl <;> simp only at * 
  · rw [show n+u.1-u.2 = i by omega] at hm
    omega
  · rw [show n+u.1-u.2 = i+1+1 by omega] at hm
    omega

theorem erase_corner (hp : level p < n) (he : col n p = i+1)
    (ha : rank x (i+1) = p.1) (h : Peak x i) :
    (board n x).erase p = board n (cut x i) := by
  ext q
  rw [Finset.mem_erase, mem_board, mem_board, cut_rank h]
  have hq : q = p ↔ q.1 = p.1 ∧ q.2 = p.2 := Prod.ext_iff
  by_cases hh : col n q = i+1
  · rw [ite_eq_left hh, hh, ha]
    unfold level col at *
    rw [Ne,hq]
    omega
  · rw [ite_eq_right hh, Nat.add_zero]
    have : q ≠ p := by rintro rfl; contradiction
    simp [this]

theorem erase_source (hx : Valid n x) (hs : Source (board n x) p) :
    (board n x).erase p = board n (cut x (col n p - 1)) := by
  have h := (mem_board.mp hs.1).1
  have hl := (col_bounds h).1
  obtain ⟨a,b⟩ := corner_of_source hx hs
  exact erase_corner h (Nat.sub_add_cancel hl).symm (by rwa [Nat.sub_add_cancel hl]) a

theorem valid_erase (hx : Valid n x) (hs : Source (board n x) p) :
    Valid n (cut x (col n p - 1)) := by
  have h := (mem_board.mp hs.1).1
  obtain ⟨hl,hu⟩ := col_bounds h
  obtain ⟨a,b⟩ := corner_of_source hx hs
  refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx.1,?_,?_⟩
  · rw [cut_rank a,ite_eq_right (by omega),Nat.add_zero,hx.2.1]
  · intro j hj
    rw [cut_rank a]
    by_cases e : j = col n p - 1 + 1
    · rw [ite_eq_left e,e,Nat.sub_add_cancel hl,b]
      unfold col level at *
      omega
    · rw [ite_eq_right e,Nat.add_zero]
      exact hx.2.2 j hj

theorem exists_source (hx : Valid n x) (hi : i+2 ≤ 2*n)
    (hp : Peak x i) (hc : Valid n (cut x i)) :
    ∃ p, Source (board n x) p ∧ col n p = i+1 := by
  have h0 := hc.2.2 (i+1) (by omega)
  rw [cut_rank hp, ite_eq_left rfl] at h0
  have h1 := (rank_bound x (show i+1 ≤ 2*n by omega)).2
  rw [hx.2.1] at h1
  let a := rank x (i+1)
  let b := n+a-(i+1)
  have hl : level (a,b) < n := by
    change a+b < n
    unfold b a; omega
  have he : col n (a,b) = i+1 := by
    change n+a-b = i+1
    unfold b a; omega
  exact ⟨(a,b),source_of_corner hl he rfl hp,he⟩

end
end Pyramid

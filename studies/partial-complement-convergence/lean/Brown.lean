import Witness

noncomputable section
namespace Dispersion
open Finset


variable {r z : Seq} {n : ℕ}

theorem repair {θ : ℝ} (h : 0 < θ) (a : R z)
    (p : Same z (T (rank θ)) (down θ n)) :
    Same (T z) (rank θ) (n+1) ↔ rank θ (n+1) < z (down θ n + 1) := by
  have u := (cutoff (rank_R h) (rank_dual h) n (down θ n+1))
  rw [show gap (rank θ) = down θ by rw [rank,gap_integral]] at u
  have w : rank θ (n+1) < T (rank θ) (down θ n+1) := by
    have q := (rank_R h).separate (T (rank θ) (down θ n)) (n+1)
    change T (rank θ) (down θ n + 1) ≠ _ at q
    omega
  have c : T (T (rank θ)) = rank θ := (fixed_iff (rank_R h)).mpr ⟨θ,h,Or.inl rfl⟩
  constructor
  · intro b
    have t := a.last (down θ n) n
    rw [gap,b _ le_rfl,b _ (Nat.le_succ _)] at t
    have s : gap (rank θ) n = down θ n := by rw [rank,gap_integral]
    rw [gap] at s
    omega
  intro v
  have q := agreement a (rank_R h).transpose p (k := n+1)
    (by rw [c]; exact w) (by rw [c]; exact v)
  rw [c] at q
  exact q

def Fraction (c d : ℕ) := 0 < c ∧ 0 < d ∧ Nat.Coprime c d

def Conjecture51 := ∀ c d : ℕ, Fraction c d → ∀ r : Seq, R r → ∀ n : ℕ, 1 ≤ n →
    Same r (rank (c/d)) n → r (n+1) ≥ rank (c/d) (n+1) →
    Same (T r) (T (rank (c/d))) (down (c/d) n)

def Conjecture52 := ∀ c d : ℕ, Fraction c d → ∀ r : Seq, R r → ∀ n : ℕ, 1 ≤ n →
    Same r (rank (c/d)) n → r (n+1)+2 ≤ rank (c/d) (n+1) →
    T r (n+1)+1 = T (rank (c/d)) (n+1)

def Conjecture53 := ∀ c d : ℕ, Fraction c d → ∀ r : Seq, R r → ∀ n : ℕ, 1 ≤ n →
    Same r (rank (c/d)) n → r (n+1)+1 = rank (c/d) (n+1) →
    T r (n+1) = T (rank (c/d)) (n+1)

def Conjecture54 := ∀ c d : ℕ, Fraction c d → ∀ n : ℕ, 1 ≤ n → ∀ z : Seq, R z →
    Same z (T (rank (c/d))) (down (c/d) n) →
    (∀ i ≥ down (c/d) n, z (i+1)-z i ≥ z i-z (i-1)) → Same (T z) (rank (c/d)) (n+1)

theorem conjecture51 : Conjecture51 := by
  rintro c d ⟨u,v,_⟩ r a n _ p w
  exact rigidity a (by positivity) p w

theorem conjecture52 : ¬Conjecture52 := by
  intro h
  have v := h 1 1 (by unfold Fraction; decide) _ (witness 1 0 2) 1 le_rfl
  norm_num at v
  obtain ⟨u,w,m,_,_,t⟩ := ref_one
  have q := trial 1 0 2 0 2 (by decide) (by decide) (by decide) (by decide)
  have b : Same (W 1 0 2) (rank 1) 1 := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact u.symm
    rw [w]; decide
  have a := v b (by rw [m]; decide)
  omega

theorem conjecture53 : ¬Conjecture53 := by
  intro h
  have v := h 1 2 (by unfold Fraction; decide) _ (witness 0 0 2) 1 le_rfl
  norm_num at v
  obtain ⟨u,w,m,t⟩ := ref_half
  have q := trial 0 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
  have b : Same (W 0 0 2) (rank (1/2)) 1 := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact u.symm
    rw [w]; decide
  have a := v b (by rw [m]; decide)
  omega

theorem convex_witness (i : ℕ) (hi : 2 ≤ i) :
    W 0 1 1 (i+1)-W 0 1 1 i ≥ W 0 1 1 i-W 0 1 1 (i-1) := by
  have t := gap_integral (form 0 1 1)
  have a := congrFun t i
  have b := congrFun t (i-1)
  have v := (witness 0 1 1).2.1 (Nat.lt_succ_self i)
  have w := (witness 0 1 1).2.1 (Nat.sub_lt (show 0 < i by omega) Nat.one_pos)
  unfold W at *
  rw [gap] at a
  rw [gap,Nat.sub_add_cancel (by omega)] at b
  have e : form 0 1 1 (i-1) ≤ form 0 1 1 i := by
    unfold form
    split_ifs <;> omega
  change integrate _ i < integrate _ (i+1) at v
  omega

theorem conjecture54 : ¬Conjecture54 := by
  intro h
  have v := h 1 1 (by unfold Fraction; decide) 1 le_rfl _ (witness 0 1 1)
  rw [show (↑(1:ℕ):ℝ)/↑(1:ℕ) = 1 by norm_num,
    show down 1 1 = 2 by norm_num [down],show (1:ℕ)+1=2 by rfl] at v
  obtain ⟨_,_,m,u,w,t⟩ := ref_one
  have q := trial 0 1 1 1 3 (by decide) (by decide) (by decide) (by decide)
  have b : Same (W 0 1 1) (T (rank 1)) 2 := by
    intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact u.symm
    · rw [w]; decide
    rw [t]; decide
  have a := v b convex_witness 2 le_rfl
  omega

end Dispersion

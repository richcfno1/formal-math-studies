import Genus
import Mathlib.Algebra.BigOperators.Fin

namespace IdealWidth
open Finset

variable {d q r : ℕ} {k : Vec (Fin d)}

def stair (d q r : ℕ) (i : Fin d) := q + if i.val < r then 1 else 0

def ordinary (d q r : ℕ) : Set ℕ :=
  {n | (d+1) ∣ n ∨ (d+1)*q + r < n}

theorem stair_sum (q : ℕ) (hr : r ≤ d) : wt (stair d q r) = d*q+r := by
  have he : (∑ i : Fin d, if i.val < r then 1 else (0:ℕ)) = r := by
    rw [Finset.sum_fin_eq_sum_range (c := fun n => if n < r then 1 else (0:ℕ))]
    trans ∑ i ∈ range d, if i < r then 1 else (0:ℕ)
    · apply sum_congr rfl
      intro i hi
      rw [dite_eq_left (mem_range.mp hi)]
    rw [← sum_filter]
    have : (range d).filter (fun i => i < r) = range r := by
      ext i
      simp only [mem_range,mem_filter]
      omega
    simp [this]
  unfold wt stair
  rw [sum_add_distrib,he]
  simp

theorem stair_flat (d q r : ℕ) : Flat (stair d q r) := by
  intro i j
  unfold stair
  split_ifs <;> omega

theorem stair_desc (d q r : ℕ) : Antitone (stair d q r) := by
  intro i j hij
  have he : i.val ≤ j.val := hij
  unfold stair
  split_ifs <;> omega

theorem flat_unique {a b : Vec (Fin d)} (ha : Flat a) (hb : Flat b)
    (hla : Antitone a) (hlb : Antitone b) (he : wt a = wt b) : a = b := by
  by_contra hn
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := differences he hn
  rcases le_total i j with h | h
  · have := hla h
    have := hb j i
    omega
  · have := hlb h
    have := ha i j
    omega

theorem ordinary_numerical (hq : 0 < q) (d r : ℕ) : Numerical d (ordinary d q r) := by
  refine ⟨Or.inl (dvd_zero _),Or.inl (dvd_refl _),?_,?_,(d+1)*q + r + 1,?_⟩
  · rintro a (ha|ha) b (hb|hb)
    · exact Or.inl (Nat.dvd_add ha hb)
    all_goals exact Or.inr (by omega)
  · rintro a (ha|ha) he
    · exact Nat.le_of_dvd he ha
    · have := Nat.mul_le_mul_left (d+1) (show 1 ≤ q from hq)
      rw [mul_one] at this
      omega
  · exact fun _ hn => Or.inr hn

theorem ordinary_coords (hq : 0 < q) (hr : r ≤ d) :
    coords d (ordinary d q r) = stair d q r := by
  have hs := ordinary_numerical hq d r
  have ht := closed hs (self_normal hs)
  funext i
  have test (a : ℕ) : code i a ∈ ordinary d q r ↔ stair d q r i ≤ a := by
    have h₁ (h : a < q) : code i a ≤ (d+1)*q+r := by
      have := Nat.mul_le_mul_left (d+1) (show a+1 ≤ q from h)
      rw [Nat.mul_succ] at this
      unfold code
      omega
    have h₂ (h : q < a) : (d+1)*q+r < code i a := by
      have := Nat.mul_le_mul_left (d+1) (show q+1 ≤ a from h)
      rw [Nat.mul_succ] at this
      unfold code
      omega
    have hd : ¬(d+1) ∣ code i a := by
      intro h
      have := Nat.mod_eq_zero_of_dvd h
      rw [code_mod] at this
      omega
    change _ ∨ _ ↔ _
    rw [or_iff_right hd]
    unfold stair
    rcases lt_trichotomy a q with h|rfl|h
    · have := h₁ h
      split <;> omega
    · unfold code
      split <;> omega
    · have := h₂ h
      split <;> omega
  exact le_antisymm ((mem_code ht).mp ((test _).mpr le_rfl)) ((test _).mp (at_coord ht i))

theorem ordinary_genus (hq : 0 < q) (hr : r ≤ d) :
    genus (ordinary d q r) = d*q+r := by
  have hs := ordinary_numerical hq d r
  rw [genus_sum (closed hs (self_normal hs)),ordinary_coords hq hr,stair_sum q hr]

theorem full_box (hq : 0 < q) (hr : r ≤ d) (hk : k ≤ stair d q r) :
    Normal (ordinary d q r) (expand k) := by
  have hs := ordinary_numerical hq d r
  have sub : ordinary d q r ⊆ expand k := by
    rw [inclusion (closed hs (self_normal hs)) (expand_closed k),expand_exact,ordinary_coords hq hr]
    exact hk
  refine ⟨Or.inl (dvd_zero _),?_⟩
  rintro a ha b (hb|hb)
  · exact expand_step k ha hb
  · exact sub (Or.inr (by omega))

end IdealWidth

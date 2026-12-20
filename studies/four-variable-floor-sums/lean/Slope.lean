import Differences

namespace Floors

theorem step_range {m b : ℤ} (hm : 0 < m) (hb : 0 ≤ b) (h : b ≤ m) (x : ℤ) :
    0 ≤ (x+b)/m-x/m ∧ (x+b)/m-x/m ≤ 1 := by
  have g := Int.ediv_le_ediv hm (show x ≤ x+b by omega)
  have w := Int.ediv_le_ediv hm (show x+b ≤ x+m by omega)
  rw [Int.add_ediv_of_dvd_right (dvd_refl m), Int.ediv_self (by omega)] at w
  omega

theorem slope {m a b c d e : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ e)
    (h : a+e ≤ m) : E m [a,b,c,d,e] ≤ 3*a := by
  have t (i : ℕ) (hi : i ∈ Finset.range a.toNat) :
      -3 ≤ diff (fun t => t/m) [b,c,d,e] i := by
    rw [Finset.mem_range] at hi
    have bnd := step_range hm hb (by omega)
    have b1 := bnd ((i:ℤ)+b+c+d)
    have b2 := bnd ((i:ℤ)+b+c)
    have b3 := bnd ((i:ℤ)+b+d)
    have b4 := bnd ((i:ℤ)+c+d)
    have b5 := bnd ((i:ℤ)+b)
    have b6 := bnd ((i:ℤ)+c)
    have b7 := bnd ((i:ℤ)+d)
    simp only [diff]
    rw [Int.ediv_eq_zero_of_lt (a := (i:ℤ)+e) (by omega) (by omega),
      Int.ediv_eq_zero_of_lt (a := (i:ℤ)) (by omega) (by omega)]
    omega
  have hh := Finset.sum_le_sum t
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  have p := prefix_eq m hm [b,c,d,e] a.toNat
  rw [Int.toNat_of_nonneg ha] at p hh
  omega

theorem slope_box {m a b c d e : ℤ} (hm : 0 < m) (ha : 0 ≤ a) (he : e ≤ m)
    (hae : a ≤ e) : E m [a,b,c,d,e] ≤ 3*a ∧ E m [a,b,c,d,e] ≤ 3*(m-e) := by
  by_cases h : a+e ≤ m
  · have := slope (b:=b) (c:=c) (d:=d) hm ha (by omega) h
    omega
  · have r : E m [m-e,m-d,m-c,m-b,m-a] = E m [a,b,c,d,e] := by
      exact (perm m (List.reverse_perm ([a,b,c,d,e].map (m-·)))).trans
        (reflect m hm _ (by simp))
    have h' := slope (b:=m-d) (c:=m-c) (d:=m-b) (a:=m-e) (e:=m-a) hm
      (by omega) (by omega) (by omega)
    omega

theorem sort_five (A : List ℤ) (h : A.length = 5) :
    ∃ a b c d e : ℤ, [a,b,c,d,e].Perm A ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e := by
  let le (a b : ℤ) := decide (a ≤ b)
  have p := List.mergeSort_perm A le
  have r := List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
    (by simp [le]; omega) A
  have l := p.length_eq.trans h
  generalize A.mergeSort le = B at p r l
  obtain ⟨a, B, rfl, l1⟩ := List.length_eq_succ_iff.mp l
  obtain ⟨b, B, rfl, l2⟩ := List.length_eq_succ_iff.mp l1
  obtain ⟨c, B, rfl, l3⟩ := List.length_eq_succ_iff.mp l2
  obtain ⟨d, B, rfl, l4⟩ := List.length_eq_succ_iff.mp l3
  obtain ⟨e, B, rfl, l5⟩ := List.length_eq_succ_iff.mp l4
  simp only [List.length_eq_zero_iff] at l5
  subst B
  simp [List.pairwise_cons, le] at r
  exact ⟨a,b,c,d,e,p,r.1.1,r.2.1.1,r.2.2.1.1,r.2.2.2⟩

end Floors

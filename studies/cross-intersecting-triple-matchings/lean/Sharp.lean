import Transport
import Residual

/-! The first exceptional uniformity and its unique maximizer. -/
namespace Cross
open Finset
variable {V : Type} [DecidableEq V] {F : Family V} {k : ℕ}

theorem pairs (h : Valid k F) (p : ∀ C ∈ F, C.card = 2) :
    score F ≤ Nat.choose (2*k) k := by
  rw [pair_score F p,mul_comm]
  exact class_count h

theorem two (h : Valid 2 F) : score F ≤ 6 := by
  have p (C : Class V) (c : C ∈ F) : C.card = 2 := le_antisymm (h.small c) (h.many c)
  exact pairs h p

theorem pair_after (h : Valid 3 F) {C : Class V} (c : C ∈ F) (a : C.card = 3)
    (p : ∀ D ∈ F, D ≠ C → D.card = 2) :
    score F ≤ 20 := by
  obtain ⟨D,d,n⟩ := another h.2.1 C
  obtain ⟨U,u,W,w,z⟩ := one_lt_card.mp (h.many d)
  obtain ⟨g⟩ := grid_exists h c d n.symm a u w z
  have bound := g.twelve h c d u w
  have m (T : Class V) (t : T ∈ rest F C D) : T.card = 2 :=
    p T (rest_sub t) (rest_mem.mp t).2.1
  have e := rest_score c d n.symm
  rw [a,p D d n,pair_score _ m] at e
  rw [h.blocks rest_sub] at bound
  have l : (∑ T ∈ rest F C D, T.card) = (rest F C D).card*2 := by
    calc
      _ = ∑ _ ∈ rest F C D, 2 := sum_congr rfl m
      _ = _ := by simp
  rw [l] at bound
  omega

theorem rigid (h : Valid 3 F) (p : 20 < score F) : score F = 24 ∧ Affine F := by
  by_cases q : ∀ C ∈ F, C.card = 2
  · have t := pairs h q
    exact (not_lt_of_ge (show score F ≤ 20 from t) p).elim
  push Not at q
  obtain ⟨C,c,e⟩ := q
  have a : C.card = 3 := by have := h.small c; have := h.many c; omega
  by_cases m : ∀ D ∈ F, D ≠ C → D.card = 2
  · exact (not_lt_of_ge (pair_after h c a m) p).elim
  push Not at m
  obtain ⟨D,d,n,r⟩ := m
  have b : D.card = 3 := by have := h.small d; have := h.many d; omega
  obtain ⟨U,u,W,w,z⟩ := one_lt_card.mp (h.many d)
  obtain ⟨g⟩ := grid_exists h c d n.symm a u w z
  exact g.two_triples h c d n.symm u w a b p

theorem sharp (h : Valid 3 F) : score F ≤ 24 := by
  by_cases z : 20 < score F
  · exact (rigid h z).1.le
  · omega

theorem equality : Valid 3 F ∧ score F = 24 ↔ Affine F := by
  constructor
  · rintro ⟨h,e⟩
    exact (rigid h (by omega)).2
  · exact affine_data

theorem exception : Valid 3 F ∧ Nat.choose 6 3 < score F ↔ Affine F := by
  constructor
  · rintro ⟨h,p⟩
    exact (rigid h p).2
  · intro h
    obtain ⟨a,b⟩ := affine_data h
    exact ⟨a,by rw [b]; decide⟩

theorem minimum_slack (r : ℚ) :
    (∀ (W : Type) [DecidableEq W] (A : Family W), Valid 3 A →
      (score A : ℚ) ≤ (1+r) * Nat.choose 6 3) ↔ 1/5 ≤ r := by
  have n : (Nat.choose 6 3 : ℚ) = 20 := by norm_num [Nat.choose]
  constructor
  · intro m
    have a := m Cell _ plane_valid
    rw [plane_score,n] at a
    norm_num at a
    linarith
  · intro b W i A a
    have p : (score A : ℚ) ≤ 24 := by exact_mod_cast sharp a
    rw [n]; linarith

end Cross

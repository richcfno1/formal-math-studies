import Shapes

/-! Exact two-color extremum, exact small-order extremum in all palettes,
equality cases and a quantitative bound for repeated edges. -/
namespace ColoredF5
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]
variable {S : Finset V} {I : Finset C} {H : Family V C}

def cap (n p : ℕ) :=
  if n ≤ 4 then p * n.choose 3 else
  if n ≤ 6 then p * (n-1).choose 2 else n.choose 3

def shape (S : Finset V) (I : Finset C) (H : Family V C) :=
  if S.card ≤ 4 then full S I H else
  if S.card ≤ 6 then common S I H ∨ S.card = 6 ∧ I.card = 2 ∧ mono S I H else
  mono S I H

theorem Valid.two (h : Valid S I H) (p : I.card = 2) (n : 7 ≤ S.card) :
    total I H ≤ S.card.choose 3 ∧ (total I H = S.card.choose 3 → mono S I H) := by
  obtain ⟨i,j,d,e⟩ := card_eq_two.mp p
  have u : i ∈ I := by rw [e]; simp
  have v : j ∈ I := by rw [e]; simp
  have x := h.good u v d
  have a := x.large n
  have m : mass (pair H i j) S = total I H := by
    rw [h.pair_mass u v,total,e,sum_pair d]
  rw [m] at a
  refine ⟨a.1,fun z => ?_⟩
  rcases h.one_color (by omega) u v d (a.2 z) with q|q
  · exact mono_of_two p u v d q.1 q.2
  · exact mono_of_two p v u d.symm q.1 q.2

theorem Valid.upper (h : Valid S I H) (p : 2 ≤ I.card)
    (range : I.card = 2 ∨ S.card ≤ 6) :
    total I H ≤ cap S.card I.card ∧
    (total I H = cap S.card I.card → shape S I H) := by
  unfold cap shape
  split_ifs with a b
  · exact h.all
  · exact h.small (by omega) b p
  · exact h.two (by omega) (by omega)

omit [DecidableEq C] in
theorem shape.size (q : shape S I H) : total I H = cap S.card I.card := by
  unfold cap
  unfold shape at q
  split_ifs at * with a b
  · exact full.size q
  · rcases q with x|⟨n,p,m⟩
    · exact x.size
    · rw [m.size,n,p]; decide
  · exact mono.size q

theorem equality (h : Valid S I H) (p : 2 ≤ I.card) (range : I.card = 2 ∨ S.card ≤ 6) :
    total I H = cap S.card I.card ↔ shape S I H :=
  ⟨(h.upper p range).2,shape.size⟩

theorem attainable (S : Finset V) (I : Finset C) (p : 2 ≤ I.card) :
    ∃ H : Family V C, Valid S I H ∧ total I H = cap S.card I.card := by
  unfold cap
  split_ifs with a b
  · exact ⟨_,full_valid a I,full.size (fun _ _ => rfl)⟩
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨_,star_valid S v I,star_size hv _⟩
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
    exact ⟨_,mono_valid S I i,mono.size ⟨i,hi,by simp,fun j _ e => by simp [e.symm]⟩⟩

theorem sharp (S : Finset V) (I : Finset C) (p : 2 ≤ I.card)
    (range : I.card = 2 ∨ S.card ≤ 6) :
    IsGreatest {t : ℕ | ∃ H : Family V C, Valid S I H ∧ total I H = t}
      (cap S.card I.card) := by
  refine ⟨attainable S I p,?_⟩
  rintro t ⟨H,h,rfl⟩
  exact (h.upper p range).1

theorem binary (S : Finset V) :
    IsGreatest {t : ℕ | ∃ H : Family V (Fin 2), Valid S univ H ∧ total univ H = t}
      (cap S.card 2) := by
  simpa using sharp S (univ : Finset (Fin 2)) (by simp) (Or.inl (by simp))

theorem Valid.gap (h : Valid S I H) (n : 7 ≤ S.card)
    {i j : C} (u : i ∈ I) (v : j ∈ I) (d : i ≠ j) :
    17 * (#(H i) + #(H j)) + #(H i ∩ H j) ≤ 17 * S.card.choose 3 := by
  have a := (h.good u v d).stability n
  have m : mass (repetitions (pair H i j)) S = #(H i ∩ H j) := by
    have b : H i ∩ H j ⊆ triples S := inter_subset_left.trans (h.1 _ u)
    rw [mass,← inter_eq_right.mpr b]
    have r : ∀ e ∈ triples S, repetitions (pair H i j) e =
        if e ∈ H i ∩ H j then (1:ℕ) else 0 := by
      intro e _
      simp only [repetitions,pair,bit,mem_inter]
      split_ifs <;> first | rfl | tauto
    rw [sum_congr rfl r,← sum_filter,filter_mem_eq_inter,sum_const]
    simp
  rwa [h.pair_mass u v,m] at a

end ColoredF5

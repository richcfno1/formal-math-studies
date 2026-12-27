import Intervals
import Mathlib.Data.Finset.Max

/-! Shortest paths through feasible protection sets at a fixed budget. -/
namespace Outage

open Finset

variable {J : Type} [Fintype J] {W : J → Finset ℕ} {H E : Finset ℕ} {b : ℕ}

variable {A Z : Finset ℕ} {n : ℕ}

def Move (H A : Finset ℕ) : Prop :=
  ∃ t ∈ H, ∃ u ∉ H, A = insert u (H.erase t)

def Route (W : J → Finset ℕ) (b : ℕ) (H Z : Finset ℕ) : ℕ → Prop
  | 0 => H = Z ∧ Robust W H b
  | n+1 => Robust W H b ∧ ∃ A, Move H A ∧ Route W b A Z n

theorem move_back (m : Move H A) : Move A H := by
  obtain ⟨t,ht,u,hu,rfl⟩ := m
  have ne : t ≠ u := fun eq => hu (eq ▸ ht)
  refine ⟨u,mem_insert_self ..,t,by simp [ne],?_⟩
  simp [ht,erase_insert (show u ∉ H.erase t from fun e => hu (mem_of_mem_erase e))]

theorem move_size (m : Move H A) : H.card = A.card := by
  obtain ⟨t,ht,u,hu,rfl⟩ := m
  rw [card_insert_of_notMem (by simp [hu]), card_erase_add_one ht]

omit [Fintype J] in
theorem route_append (h : Route W b H A n) (m : Move A Z) (hz : Robust W Z b) :
    Route W b H Z (n+1) := by
  induction n generalizing H with
  | zero =>
    obtain ⟨rfl,s⟩ := h
    exact ⟨s,_,m,rfl,hz⟩
  | succ _ ih =>
    obtain ⟨s,B,e,z⟩ := h
    exact ⟨s,B,e,ih z⟩

omit [Fintype J] in
theorem route_reverse (h : Route W b H Z n) : Route W b Z H n := by
  induction n generalizing H with
  | zero =>
    obtain ⟨rfl,s⟩ := h
    exact ⟨rfl,s⟩
  | succ _ ih =>
    obtain ⟨s,A,m,z⟩ := h
    exact route_append (ih z) (move_back m) s

omit [Fintype J] in
theorem route_lower (h : Route W b H Z n) : (H \ Z).card ≤ n := by
  induction n generalizing H with
  | zero =>
    obtain ⟨rfl,_⟩ := h
    simp
  | succ _ ih =>
    obtain ⟨_,_,⟨t,_,u,_,rfl⟩,z⟩ := h
    have sub : H \ Z ⊆ insert t (insert u (H.erase t) \ Z) := by
      intro i e
      obtain ⟨a,c⟩ := mem_sdiff.mp e
      by_cases eq : i = t
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨eq,a⟩),c⟩)
    exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (ih z) 1))

theorem nearer (hw : Windows W) (h : Robust W H b) (z : Robust W Z b)
    {t u : ℕ} (ht : t ∈ H \ Z) (hu : u ∈ Z \ H) (tu : t ≤ u)
    (low : ∀ v ∈ Z \ H, u ≤ v) :
    ∃ A, Move H A ∧ Robust W A b ∧ (A \ Z).card + 1 = (H \ Z).card := by
  let A := insert u (H.erase t)
  obtain ⟨th,tz⟩ := mem_sdiff.mp ht
  obtain ⟨uz,uh⟩ := mem_sdiff.mp hu
  refine ⟨A,⟨t,th,u,uh,rfl⟩,?_,?_⟩
  · apply (interval_test hw).mpr
    intro I hI
    by_cases safe : t ∈ I ∧ u ∉ I
    · rcases (interval_test hw).mp z I hI with e|e
      · exact Or.inl e
      refine Or.inr (e.trans (card_le_card ?_))
      intro v hv
      obtain ⟨vi,vz⟩ := mem_inter.mp hv
      have vh : v ∈ H := by
        by_contra ne
        exact safe.2 (hI t safe.1 v vi u tu (low v (mem_sdiff.mpr ⟨vz,ne⟩)))
      exact mem_inter.mpr ⟨vi,mem_insert_of_mem (mem_erase.mpr ⟨fun eq => tz (eq ▸ vz),vh⟩)⟩
    rcases (interval_test hw).mp h I hI with e|e
    · exact Or.inl e
    by_cases ti : t ∈ I
    · have ui : u ∈ I := by by_contra ne; exact safe ⟨ti,ne⟩
      have eq : I ∩ A = insert u ((I ∩ H).erase t) := by
        ext v
        by_cases vu : v = u
        · subst v
          simp [A,ui]
        simp [A,vu,and_left_comm]
      rw [Demand,eq,card_insert_of_notMem (by simp [uh]),card_erase_add_one (mem_inter.mpr ⟨ti,th⟩)]
      exact Or.inr e
    refine Or.inr (e.trans (card_le_card ?_))
    intro v hv
    obtain ⟨vi,vh⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨vi,mem_insert_of_mem (mem_erase.mpr ⟨fun eq => ti (eq ▸ vi),vh⟩)⟩
  have eq : A \ Z = (H \ Z).erase t := by
    ext v
    by_cases vu : v = u
    · subst v
      simp [A,uz]
    simp [A,vu,and_assoc]
  rw [eq,card_erase_add_one ht]

theorem equal_differences (eq : H.card = Z.card) : (H \ Z).card = (Z \ H).card := by
  have a := card_sdiff_add_card_inter H Z
  have c := card_sdiff_add_card_inter Z H
  rw [inter_comm Z H] at c
  omega

theorem shortest (hw : Windows W) (h : Robust W H b) (z : Robust W Z b)
    (eq : H.card = Z.card) : Route W b H Z (H \ Z).card := by
  generalize e : (H \ Z).card = n
  induction n generalizing H Z with
  | zero =>
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e)
    exact ⟨eq_of_subset_of_card_le sub eq.ge,h⟩
  | succ n ih =>
    have rev := (equal_differences eq).symm.trans e
    have l : (H \ Z).Nonempty := card_pos.mp (by omega)
    have r : (Z \ H).Nonempty := card_pos.mp (by omega)
    let t := (H \ Z).min' l
    let u := (Z \ H).min' r
    have a : t ∈ H \ Z := min'_mem _ _
    have c : u ∈ Z \ H := min'_mem _ _
    rcases le_total t u with v|v
    · obtain ⟨A,m,y,d⟩ := nearer hw h z a c v (fun _ k => min'_le _ _ k)
      exact ⟨h,A,m,ih y z ((move_size m).symm.trans eq) (by omega)⟩
    obtain ⟨A,m,y,d⟩ := nearer hw z h c a v (fun _ k => min'_le _ _ k)
    exact route_reverse (W := W) (b := b) (n := n+1)
      ⟨z,A,m,ih y h ((move_size m).symm.trans eq.symm) (by omega)⟩

end Outage

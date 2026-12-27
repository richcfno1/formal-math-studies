import Lower

namespace IdealWidth
open Finset
variable {d h q r : ℕ} {S : Set ℕ} {A : Family}

theorem fixed_upper (hs : Numerical d S) (hg : genus S = d*q+r) (hr : r ≤ d)
    (ha : Admissible S h A) : A.card ≤ profile h (stair d q r) := by
  have he := (genus_sum (closed hs (self_normal hs))).symm.trans (hg.trans (stair_sum q hr).symm)
  exact (profile_bound hs ha).trans (balanced_bound h he (stair_flat d q r))

theorem extremal (hq : 0 < q) (hr : r ≤ d) (h : ℕ) :
    Exact (ordinary d q r) h (profile h (stair d q r)) :=
  ⟨ordinary_attains hq hr h,fun _ ha =>
    fixed_upper (ordinary_numerical hq _ _) (ordinary_genus hq hr) hr ha⟩

theorem full_extremal (hs : Numerical d S) (hg : genus S = d*q+r) (hq : 0 < q)
    (hr : r ≤ d) (h : ℕ) :
    Attains S h (profile h (stair d q r)) ↔
      S = ordinary d q r ∨ (d = 2 ∧ h = 0 ∧ Flat (coords d S)) := by
  have ht := closed hs (self_normal hs)
  have hw := (genus_sum ht).symm.trans (hg.trans (stair_sum q hr).symm)
  constructor
  · rintro ⟨A,ha,he⟩
    have hb := profile_bound hs ha
    have hl := equality_flat h hw (stair_flat d q r) (he.ge.trans hb)
    by_cases hn : d = 2 ∧ h = 0
    · exact Or.inr ⟨hn.1,hn.2,hl⟩
    left
    have hal : Antitone (coords d S) := by
      by_cases hd : d ≤ 1
      · intro i j _
        rw [show i = j by omega]
      · exact sharp_shape hs ha hl (by omega)
          ((balanced_bound h hw (stair_flat d q r)).trans he.ge)
    have heq := flat_unique hl (stair_flat d q r) hal (stair_desc d q r) hw
    have hu := ordinary_numerical hq d r
    exact coord_inj ht (closed hu (self_normal hu)) (heq.trans (ordinary_coords hq hr).symm)
  · rintro (rfl|⟨rfl,rfl,hl⟩)
    · exact ordinary_attains hq hr _
    · have hm := (multiplicity_three hs).1
      have he := le_antisymm (balanced_bound 0 hw (stair_flat _ _ _))
        (balanced_bound 0 hw.symm hl)
      rwa [← he,two_width]

theorem genus_floor (hs : Numerical d S) : d ≤ genus S := by
  rw [genus_sum (closed hs (self_normal hs))]
  have ht : wt (fun _ : Fin d => 1) ≤ wt (coords d S) :=
    wt_le fun i => positive_coords hs i
  simpa [wt] using ht

theorem envelope (hs : Numerical d S) (hd : 0 < d) (h : ℕ) :
    let q := genus S / d
    let r := genus S % d
    (∀ A, Admissible S h A → A.card ≤ profile h (stair d q r)) ∧
    Numerical d (ordinary d q r) ∧ genus (ordinary d q r) = genus S ∧
    Exact (ordinary d q r) h (profile h (stair d q r)) ∧
    (Attains S h (profile h (stair d q r)) ↔
      S = ordinary d q r ∨ (d = 2 ∧ h = 0 ∧ Flat (coords d S))) := by
  have hq := Nat.div_pos (genus_floor hs) hd
  have hr := (Nat.mod_lt (genus S) hd).le
  have hg := (Nat.div_add_mod (genus S) d).symm
  exact ⟨fun _ ha => fixed_upper hs hg hr ha,ordinary_numerical hq _ _,
    (ordinary_genus hq hr).trans hg.symm,extremal hq hr h,full_extremal hs hg hq hr h⟩

end IdealWidth

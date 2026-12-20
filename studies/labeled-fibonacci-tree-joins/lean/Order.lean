import Binary

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

theorem val_injective : Function.Injective val := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (a:ℝ)+b*φ=(c:ℝ)+d*φ at h
  by_cases e : b=d
  · subst d
    simp at h
    simp [h]
  have ne : (b:ℝ)-d ≠ 0 := by exact_mod_cast sub_ne_zero.mpr e
  have eq : φ= (( ((c:ℚ)-a)/(b-d):ℚ):ℝ) := by
    push_cast
    apply (eq_div_iff ne).mpr
    linarith
  exact (goldenRatio_irrational.ne_rat _ eq).elim

theorem on_left (a : val p ≤ 0) (d : Bool) : val (down d p) ≤ val p := by
  cases d
  · rw [down,val_L]; nlinarith [small]
  · rw [down,val_R]; nlinarith [small]

theorem on_right (a : cap ≤ val p) (d : Bool) : val p ≤ val (down d p) := by
  have c : 0 < cap := by unfold cap; linarith [small]
  cases d
  · rw [down]
    nlinarith [left_gap p,small]
  · rw [down,val_R]
    nlinarith [small]

theorem left_bound (h : Path x p) (a : val p ≤ 0) : val x ≤ val p := by
  induction h with
  | root => exact le_rfl
  | more d h ih =>
    have b := on_left a d
    rw [down_up] at b
    exact (ih (b.trans a)).trans b

theorem right_bound (h : Path x p) (a : cap ≤ val p) : val p ≤ val x := by
  induction h with
  | root => exact le_rfl
  | more d h ih =>
    have b := on_right a d
    rw [down_up] at b
    exact b.trans (ih (a.trans b))

theorem anti (h : Path x p) (k : Path p x) : x=p := by
  by_cases a : val p ≤ 0
  · have b := left_bound h a
    exact val_injective (le_antisymm b (left_bound k (b.trans a)))
  by_cases b : cap ≤ val p
  · have c := right_bound h b
    exact val_injective (le_antisymm (right_bound k (b.trans c)) c)
  have hp : Inside p := ⟨lt_of_not_ge a,lt_of_not_ge b⟩
  obtain ⟨u,rfl⟩ := (coding x).mp (preserved hp k)
  obtain ⟨v,rfl⟩ := (coding p).mp hp
  rw [path_prefix] at h k
  rw [h.eq_of_length (le_antisymm h.length_le k.length_le)]

theorem sub_refl (p : Point) : Sub p p :=
  (correspondence _ _).mpr (.root _)

theorem sub_trans (a : Sub x y) (b : Sub y z) : Sub x z := by
  simp only [correspondence] at *
  exact trans a b

theorem sub_anti (a : Sub x y) (b : Sub y x) : x=y := by
  rw [correspondence] at a b
  exact anti a b

def Common (x y z : Point) := Sub x z ∧ Sub y z

def Least (x y z : Point) := Common x y z ∧ ∀ p, Common x y p → Sub z p

def Minimal (x y z : Point) := Common x y z ∧ ∀ p, Common x y p → Sub p z → p=z

def Conjecture : Prop := ∀ x y : Point, ∃ z, Least x y z

theorem compare_iff (hx : Inside x) (hy : Inside y) :
    (∃ p, Common x y p) ↔ Sub x y ∨ Sub y x := by
  simp only [Common,correspondence]
  exact common_inside hx hy

theorem least_iff (hx : Inside x) (hy : Inside y) :
    (∃ p, Least x y p) ↔ Sub x y ∨ Sub y x := by
  constructor
  · rintro ⟨p,h⟩
    exact (compare_iff hx hy).mp ⟨p,h.1⟩
  · rintro (h|h)
    · exact ⟨y,⟨h,sub_refl _⟩,fun _ b => b.2⟩
    · exact ⟨x,⟨sub_refl _,h⟩,fun _ b => b.1⟩

theorem addr_inside (w : List Bool) : Inside (addr w) := built _

theorem obstruction : ¬ ∃ p, Common (1,1) (-1,1) p := by
  change ¬ ∃ p, Common (addr [false]) (addr [true]) p
  rw [compare_iff (addr_inside _) (addr_inside _),sub_prefix,sub_prefix]
  simp [List.cons_prefix_cons]

theorem journal : ¬ Conjecture := by
  intro h
  obtain ⟨p,hp⟩ := h (1,1) (-1,1)
  exact obstruction ⟨p,hp.1⟩

end
end FibTrees

import Routes


/-!
Finite route elimination for all relaxation factors at once.
Each table entry is a finite set of (base allowance, rate) pairs.
-/

noncomputable section
namespace Graft
open scoped Classical

variable {V : Type} (B : Budget V)

def options : List V → V → V → Finset (ℝ × ℝ)
  | [], u, v => if u = v then {0} else {(B.base u v,B.rate u v)}
  | z::zs, u, v => options zs u v ∪
      ((options zs u z) ×ˢ (options zs z v)).image (fun p => p.1+p.2)

theorem extend {zs : List V} {u v : V} {p : ℝ × ℝ}
    (hp : p ∈ options B zs u v) (z : V) : p ∈ options B (z::zs) u v := by
  rw [options]
  exact Finset.mem_union_left _ hp

theorem insert_via {zs : List V} {u v z : V} {p q : ℝ × ℝ}
    (hp : p ∈ options B zs u z) (hq : q ∈ options B zs z v) :
    p+q ∈ options B (z::zs) u v := by
  rw [options]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, rfl⟩)

theorem step_cases {zs : List V} {u v z : V} {p : ℝ × ℝ}
    (hp : p ∈ options B (z::zs) u v) :
    p ∈ options B zs u v ∨
    ∃ a ∈ options B zs u z, ∃ b ∈ options B zs z v, p = a+b := by
  rw [options, Finset.mem_union] at hp
  rcases hp with h | h
  · exact Or.inl h
  · obtain ⟨⟨a,b⟩, hmem, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_product] at hmem
    exact Or.inr ⟨a, hmem.1, b, hmem.2, rfl⟩

theorem options_sound {zs : List V} {u v : V} {p : ℝ × ℝ}
    (hp : p ∈ options B zs u v) : Route B u v p.1 p.2 := by
  induction zs generalizing p u v with
  | nil =>
    by_cases h : u = v
    · subst v
      simp [options] at hp
      subst p
      exact .stay u
    · simp [options, h] at hp
      subst p
      exact .direct u v
  | cons z zs ih =>
    rcases step_cases B hp with h | ⟨a,ha,b,hb,rfl⟩
    · exact ih h
    · exact .join (ih ha) (ih hb)

theorem option_nonneg {zs : List V} {u v : V} {p : ℝ × ℝ}
    (hp : p ∈ options B zs u v) : (0 : ℝ × ℝ) ≤ p :=
  route_nonneg B (options_sound B hp)

theorem stay_available (zs : List V) (u : V) : 0 ∈ options B zs u u := by
  induction zs with
  | nil => simp [options]
  | cons z zs ih => exact extend B ih z

theorem direct_available (zs : List V) (u v : V) :
    ∃ p ∈ options B zs u v, p ≤ (B.base u v,B.rate u v) := by
  induction zs with
  | nil =>
    by_cases h : u = v
    · subst v
      exact ⟨0, stay_available B _ _, B.base_ok _ _, B.rate_ok _ _⟩
    · exact ⟨_, by simp [options,h], le_rfl⟩
  | cons z zs ih =>
    obtain ⟨p,hp,he⟩ := ih
    exact ⟨p, extend B hp z, he⟩

theorem add_both {a b c d : ℝ × ℝ} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d :=
  ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem add_before {p : ℝ × ℝ} (h : 0 ≤ p) (q : ℝ × ℝ) : q ≤ p+q :=
  ⟨le_add_of_nonneg_left h.1, le_add_of_nonneg_left h.2⟩

theorem add_after {p : ℝ × ℝ} (h : 0 ≤ p) (q : ℝ × ℝ) : q ≤ q+p :=
  ⟨le_add_of_nonneg_right h.1, le_add_of_nonneg_right h.2⟩

/-- Closure through a processed vertex, allowing removal of a detour
that visits the latest processed vertex more than once. -/
theorem bypass (zs : List V) {u v z : V} (hz : z ∈ zs)
    {p q : ℝ × ℝ} (hp : p ∈ options B zs u z) (hq : q ∈ options B zs z v) :
    ∃ t ∈ options B zs u v, t ≤ p+q := by
  induction zs generalizing p q u v z with
  | nil => simp at hz
  | cons x xs ih =>
    rcases step_cases B hp with hp' | ⟨a,ha,b,hb,rfl⟩ <;>
      rcases step_cases B hq with hq' | ⟨c,hc,d,hd,rfl⟩
    · rcases List.mem_cons.mp hz with rfl | hi
      · exact ⟨_, insert_via B hp' hq', le_rfl⟩
      · obtain ⟨t, ht, he⟩ := ih hi hp' hq'
        exact ⟨t, extend B ht x, he⟩
    · rcases List.mem_cons.mp hz with rfl | hi
      · exact ⟨_, insert_via B hp' hd, add_both le_rfl (add_before (option_nonneg B hc) _)⟩
      · obtain ⟨t, ht, he⟩ := ih hi hp' hc
        refine ⟨_, insert_via B ht hd, ?_⟩
        rw [← add_assoc]
        exact add_both he le_rfl
    · rcases List.mem_cons.mp hz with rfl | hi
      · exact ⟨_, insert_via B ha hq', add_both (add_after (option_nonneg B hb) _) le_rfl⟩
      · obtain ⟨t, ht, he⟩ := ih hi hb hq'
        refine ⟨_, insert_via B ha ht, ?_⟩
        rw [add_assoc]
        exact add_both le_rfl he
    · exact ⟨_, insert_via B ha hd, add_both
        (add_after (option_nonneg B hb) _)
        (add_before (option_nonneg B hc) _)⟩

variable [Fintype V]

def allOptions (u v : V) := options B Finset.univ.toList u v

theorem route_reduction {u v : V} {b t : ℝ} (h : Route B u v b t) :
    ∃ p ∈ allOptions B u v, p ≤ (b,t) := by
  induction h with
  | stay u => exact ⟨0, stay_available B _ u, le_rfl⟩
  | direct u v => exact direct_available B _ u v
  | @join u v z b c s t _ _ ih ik =>
    obtain ⟨p,hp,hle⟩ := ih
    obtain ⟨q,hq,hge⟩ := ik
    obtain ⟨m,hm,hm'⟩ := bypass B Finset.univ.toList (z:=v) (by simp) hp hq
    exact ⟨m, hm, hm'.trans (add_both hle hge)⟩

end Graft

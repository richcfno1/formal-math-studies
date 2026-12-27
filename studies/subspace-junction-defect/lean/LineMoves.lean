import Profiles

noncomputable section
namespace Junction
open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {A B C S T : Submodule K V} {p q r : Shape}

/-- The measured increments for a single extension, in the order
intersection, exterior, left, right, diagonal. -/
def step (p : Shape) (w l r h : ℤ) : Shape :=
  ⟨p.k+w, p.o+1-h, p.b+l-w, p.c+r-w, p.d+h+w-l-r⟩

theorem step_size (p : Shape) (w l r h : ℤ) : size (step p w l r h) = size p + 1 := by
  unfold size step
  dsimp
  omega

theorem rk_line {x : V} (h : x ∉ A) : rk (A ⊔ K ∙ x) = rk A + 1 := by
  unfold rk
  rw [Submodule.finrank_sup_span_singleton h, Nat.cast_add, Nat.cast_one]

theorem rk_hit {x : V} (h : x ∉ A) (hB : x ∈ A ⊔ B) :
    rk ((A ⊔ K ∙ x) ⊓ B) = rk (A ⊓ B) + 1 := by
  have e : A ⊔ K ∙ x ⊔ B = A ⊔ B := by
    rw [sup_right_comm, sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hB)]
  have hh := rk_mod (A ⊔ K ∙ x) B
  rw [e, rk_line h] at hh
  have := rk_mod A B
  omega

theorem rk_miss {x : V} (hB : x ∉ A ⊔ B) :
    rk ((A ⊔ K ∙ x) ⊓ B) = rk (A ⊓ B) + 0 := by
  have h : x ∉ A := fun g => hB (mem_sup_left g)
  have hh := rk_mod (A ⊔ K ∙ x) B
  rw [sup_right_comm, rk_line hB, rk_line h] at hh
  have := rk_mod A B
  omega

theorem step_realized {x : V} {w l r h : ℤ} (hx : x ∉ A)
    (hw : rk ((A ⊔ K ∙ x) ⊓ (B ⊓ C)) = rk (A ⊓ (B ⊓ C)) + w)
    (hl : rk ((A ⊔ K ∙ x) ⊓ B) = rk (A ⊓ B) + l)
    (hr : rk ((A ⊔ K ∙ x) ⊓ C) = rk (A ⊓ C) + r)
    (hh : rk ((A ⊔ K ∙ x) ⊓ (B ⊔ C)) = rk (A ⊓ (B ⊔ C)) + h) :
    ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) w l r h := by
  refine ⟨A ⊔ K ∙ x, le_sup_left, ?_⟩
  have := rk_line hx
  apply shape_ext <;> simp only [profile, step] <;> omega

theorem grow_core (h : (profile B C A).k < (frame B C).k) :
    ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) 1 1 1 1 := by
  have hn : ¬ B ⊓ C ≤ A := by
    intro g
    change rk (A ⊓ (B ⊓ C)) < rk (B ⊓ C) at h
    exact h.ne (congrArg rk (inf_eq_right.mpr g))
  obtain ⟨x, hx, ha⟩ := not_le_iff_exists_mem_notMem.mp hn
  exact step_realized ha (rk_hit ha (mem_sup_right hx))
    (rk_hit ha (mem_sup_right hx.1)) (rk_hit ha (mem_sup_right hx.2))
    (rk_hit ha (mem_sup_right (mem_sup_left hx.1)))

theorem grow_out (h : (profile B C A).o < (frame B C).o) :
    ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) 0 0 0 0 := by
  have hn : ¬ ⊤ ≤ A ⊔ (B ⊔ C) := by
    intro g
    have := rk_mono g
    have := rk_mod A (B ⊔ C)
    simp only [profile, frame] at h
    omega
  obtain ⟨x, _, hd⟩ := not_le_iff_exists_mem_notMem.mp hn
  have ha : x ∉ A := fun hx => hd (mem_sup_left hx)
  have hb : x ∉ A ⊔ B := fun hx => hd (sup_le_sup_left le_sup_left A hx)
  have hc : x ∉ A ⊔ C := fun hx => hd (sup_le_sup_left le_sup_right A hx)
  have hw : x ∉ A ⊔ (B ⊓ C) := fun hx => hb (sup_le_sup_left inf_le_left A hx)
  exact step_realized ha (rk_miss hw) (rk_miss hb) (rk_miss hc) (rk_miss hd)

theorem left_witness (h : (profile B C A).b + (profile B C A).d < (frame B C).b) :
    ∃ x ∈ B, x ∉ A ⊔ C := by
  apply not_le_iff_exists_mem_notMem.mp
  intro g
  have e : A ⊔ (B ⊔ C) = A ⊔ C :=
    le_antisymm (sup_le le_sup_left (sup_le g le_sup_right)) (sup_le_sup_left le_sup_right A)
  have he := rk_mod A (B ⊔ C)
  rw [e] at he
  have := rk_mod B C
  have := rk_mod A C
  simp only [profile, frame] at h
  omega

theorem right_witness (h : (profile B C A).c + (profile B C A).d < (frame B C).c) :
    ∃ y ∈ C, y ∉ A ⊔ B := by
  apply left_witness
  simp only [profile, frame, inf_comm C B, sup_comm C B] at h ⊢
  omega

theorem grow_left (h : (profile B C A).b + (profile B C A).d < (frame B C).b) :
    ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) 0 1 0 1 := by
  obtain ⟨x, hx, hc⟩ := left_witness h
  have ha : x ∉ A := fun g => hc (mem_sup_left g)
  have hw : x ∉ A ⊔ (B ⊓ C) := fun g => hc (sup_le_sup_left inf_le_right A g)
  exact step_realized ha (rk_miss hw) (rk_hit ha (mem_sup_right hx))
    (rk_miss hc) (rk_hit ha (mem_sup_right (mem_sup_left hx)))

theorem grow_right (h : (profile B C A).c + (profile B C A).d < (frame B C).c) :
    ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) 0 0 1 1 := by
  obtain ⟨y, hy, hb⟩ := right_witness h
  have ha : y ∉ A := fun g => hb (mem_sup_left g)
  have hw : y ∉ A ⊔ (B ⊓ C) := fun g => hb (sup_le_sup_left inf_le_left A g)
  exact step_realized ha (rk_miss hw) (rk_miss hb) (rk_hit ha (mem_sup_right hy))
    (rk_hit ha (mem_sup_right (mem_sup_right hy)))

theorem grow_diag (hl : (profile B C A).b + (profile B C A).d < (frame B C).b)
    (hr : (profile B C A).c + (profile B C A).d < (frame B C).c) :
    ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) 0 0 0 1 := by
  obtain ⟨x, hx, hc⟩ := left_witness hl
  obtain ⟨y, hy, hb⟩ := right_witness hr
  have gx : x+y ∉ A ⊔ B := by
    intro g
    apply hb
    simpa using (A ⊔ B).sub_mem g (mem_sup_right hx)
  have gy : x+y ∉ A ⊔ C := by
    intro g
    apply hc
    simpa using (A ⊔ C).sub_mem g (mem_sup_right hy)
  have ha : x+y ∉ A := fun g => gx (mem_sup_left g)
  have hw : x+y ∉ A ⊔ (B ⊓ C) := fun g => gx (sup_le_sup_left inf_le_left A g)
  exact step_realized ha (rk_miss hw) (rk_miss gx) (rk_miss gy)
    (rk_hit ha (mem_sup_right (mem_sup.mpr ⟨x, hx, y, hy, rfl⟩)))

theorem split_diag (h : 0 < (profile B C A).d) :
    ∃ S, A ≤ S ∧ profile B C S = step (profile B C A) 0 1 1 1 := by
  have hn : ¬ (A ⊔ B) ⊓ (A ⊔ C) ≤ A ⊔ (B ⊓ C) := by
    intro g
    have := rk_mono g
    have := rk_mod A B
    have := rk_mod A C
    have := rk_mod A (B ⊓ C)
    have := rk_mod A (B ⊔ C)
    have := rk_mod B C
    have he := rk_mod (A ⊔ B) (A ⊔ C)
    rw [sup_sup_sup_comm, sup_idem] at he
    simp only [profile] at h
    omega
  obtain ⟨x, hx, hw⟩ := not_le_iff_exists_mem_notMem.mp hn
  have ha : x ∉ A := fun g => hw (mem_sup_left g)
  exact step_realized ha (rk_miss hw) (rk_hit ha hx.1) (rk_hit ha hx.2)
    (rk_hit ha (sup_le_sup_left le_sup_left A hx.1))

end Junction

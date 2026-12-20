import Direction
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Node

structure Choice (g : Palette) (N : Node) (t : ℝ) : Prop where
  ready : Ready g N
  low : 1 ≤ 3*t
  high : 4*t ≤ 3

structure Sound (g : Palette) : Prop where
  bound : 2*(40*g.D) ≤ g.a*g.M
  big : 80 ≤ g.D

namespace Sound
variable {g : Palette} (s : Sound g)

abbrev State (g : Palette) := {N : Node // Ready g N}

def dir (s : Sound g) (w : State g) : Bool :=
  Classical.choose (choose_step s.bound w.property)

def advance (s : Sound g) (w : State g) : State g :=
  ⟨w.val.step (s.dir w),Classical.choose_spec (choose_step s.bound w.property)⟩

theorem turn (w : State g) (bad : s.dir w = false) :
    s.dir (s.advance w) = true := by
  by_contra! no
  have e : s.dir (s.advance w) = false := by simpa using no
  have z := (s.advance (s.advance w)).property.right
  change (Node.step (w.val.step (s.dir w)) (s.dir (s.advance w))).R.len ≤
    2*(Node.step (w.val.step (s.dir w)) (s.dir (s.advance w))).L.len at z
  rw [e,bad] at z
  simp only [step,Bool.false_eq_true,↓reduceIte,Ray.len_plus] at z
  have := w.property.reg.2.1
  omega

def J (s : Sound g) : State g → ℕ → Set ℝ
  | _,0 => Set.Icc 0 1
  | w,m+1 => branch (s.dir w) '' J s (s.advance w) m

theorem unit (w : State g) (m : ℕ) : s.J w m ⊆ Set.Icc 0 1 := by
  induction m generalizing w with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    rw [J]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨x0,x1⟩ := ih _ hx
    have p : 0 < 1+x := by linarith
    rw [Set.mem_Icc]
    cases s.dir w <;> simp only [branch,Bool.false_eq_true,↓reduceIte]
    all_goals exact ⟨by positivity,(div_le_iff₀ p).mpr (by linarith)⟩

theorem nest (w : State g) (m : ℕ) : s.J w (m+1) ⊆ s.J w m := by
  induction m generalizing w with
  | zero => exact s.unit w 1
  | succ m ih =>
    change branch (s.dir w) '' s.J (s.advance w) (m+1) ⊆ branch (s.dir w) '' s.J (s.advance w) m
    exact Set.image_mono (ih _)

theorem closed (w : State g) (m : ℕ) : IsCompact (s.J w m) ∧ (s.J w m).Nonempty := by
  induction m generalizing w with
  | zero => exact ⟨isCompact_Icc,Set.nonempty_Icc.mpr (by norm_num)⟩
  | succ m ih =>
    rw [J]
    obtain ⟨hc,hn⟩ := ih (s.advance w)
    refine ⟨hc.image_of_continuousOn ?_,hn.image _⟩
    have e : ∀ t ∈ s.J (s.advance w) m, 1+t ≠ 0 := by
      intro t ht
      linarith [(s.unit _ _ ht).1]
    cases s.dir w
    · exact continuousOn_id.div (continuousOn_const.add continuousOn_id) e
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) e

def limit (s : Sound g) (w : State g) (t : ℝ) : Prop := ∀ m, t ∈ s.J w m

theorem exists_limit (w : State g) : ∃ t, s.limit w t := by
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (s.J w) (s.nest w) (fun m => (s.closed w m).2) (s.closed w 0).1
    (fun m => (s.closed w m).1.isClosed)
  exact ⟨t,Set.mem_iInter.mp ht⟩

theorem tail {w : State g} {t : ℝ} (h : s.limit w t) :
    ∃ u, s.limit (s.advance w) u ∧ branch (s.dir w) u = t := by
  obtain ⟨u,hu,he⟩ := (show t ∈ branch (s.dir w) '' s.J (s.advance w) 0 from h 1)
  refine ⟨u,?_,he⟩
  intro m
  obtain ⟨v,hv,ve⟩ := (show t ∈ branch (s.dir w) '' s.J (s.advance w) m from h (m+1))
  have u0 := (s.unit _ _ hu).1
  have v0 := (s.unit _ _ hv).1
  have z := he.trans ve.symm
  have eq : u = v := by
    have up : 0 < 1+u := by linarith
    have vp : 0 < 1+v := by linarith
    unfold branch at z
    split at z
    all_goals field_simp at z; linarith
  exact eq ▸ hv

theorem low {w : State g} {t : ℝ} (h : s.limit w t) : 1 ≤ 3*t := by
  obtain ⟨u,hu,rfl⟩ := s.tail h
  obtain ⟨a,b⟩ := s.unit _ _ (hu 0)
  have up : 0 < 1+u := by linarith
  cases e : s.dir w
  · obtain ⟨v,hv,hvu⟩ := s.tail hu
    rw [s.turn w e] at hvu
    obtain ⟨f,k⟩ := s.unit _ _ (hv 0)
    have vp : 0 < 1+v := by linarith
    change 1/(1+v) = u at hvu
    have : 1 ≤ 2*u := by
      have z := (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) vp
        (show 1+v ≤ 2 by linarith))
      linarith
    change 1 ≤ 3*(u/(1+u))
    field_simp
    linarith
  · change 1 ≤ 3*(1/(1+u))
    field_simp
    linarith

theorem range {w : State g} {t : ℝ} (h : s.limit w t) : Choice g w.val t := by
  refine ⟨w.property,s.low h,?_⟩
  obtain ⟨u,hu,rfl⟩ := s.tail h
  have e := s.low hu
  have b := (s.unit _ _ (hu 0)).2
  have up : 0 < 1+u := by linarith
  cases s.dir w <;> simp only [branch,Bool.false_eq_true,↓reduceIte]
  all_goals field_simp; linarith
end Sound
end Node

end
end Balance

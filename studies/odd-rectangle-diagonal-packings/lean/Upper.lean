import Height
import Cut
open Finset
namespace OddGrids

theorem restrict {w h : ℤ} {E F : Finset Segment} (u : Selection w h E) (q : F ⊆ E) :
    Selection w h F :=
  ⟨fun e he => u.unit e (q he), fun e he d hd => u.ends e (q he) d (q hd),
    fun e he d hd => u.cells e (q he) d (q hd)⟩

def Fits (w h p : ℤ) : Prop := 4*(w-p)*(h-p) ≤ p^2

theorem areaBound {w h : ℤ} {E : Finset Segment} (hw : 0 < w) (hh : 0 < h)
    (sel : Selection w h E) :
    ∃ p : ℤ, 0 ≤ p ∧ p ≤ min w h ∧ Fits w h p ∧ (E.card:ℤ) ≤ 2*w*h-p := by
  let R := E.filter red
  let B := E.filter (fun e => ¬red e)
  let r := w*h - R.card
  let s := w*h - B.card
  have cr : ∀ e ∈ R, red e ↔ True := fun e he => iff_true_intro (mem_filter.mp he).2
  have cb : ∀ e ∈ B, red e ↔ False := fun e he => iff_false_intro (mem_filter.mp he).2
  have ub : ∀ c ⊆ live w h B, Increasing c → (c.card:ℤ) ≤ s := by
    intro c hc ic
    apply lost hw.le hh.le (restrict sel (filter_subset _ _)) cb hc
    intro a ha b hb eq
    by_contra h
    have := ic a ha b hb h
    simp only [Precedes] at eq
    grind
  have ur : ∀ c ⊆ live w h R, Decreasing c → (c.card:ℤ) ≤ r := by
    intro c hc ic
    apply lost hw.le hh.le (restrict sel (filter_subset _ _)) cr hc
    intro a ha b hb eq
    by_contra h
    have := ic a ha b hb h
    simp only [Precedes] at eq
    grind
  have h1 : 0 ≤ r := by simpa using ur ∅ (empty_subset _) (by simp [Decreasing])
  have h2 : 0 ≤ s := by simpa using ub ∅ (empty_subset _) (by simp [Increasing])
  have tot : (E.card:ℤ) = 2*w*h-(s+r) := by
    have h3 : R.card + B.card = E.card := card_filter_add_card_filter_not red
    dsimp [r,s]
    rw [← h3]
    push_cast
    ring
  by_cases e : s+r < min w h
  · have cover : grid w h ⊆ live w h B ∪ live w h R := by
      intro p hp
      by_contra hz
      simp only [mem_union,live,mem_filter,hp,true_and] at hz
      push Not at hz
      obtain ⟨⟨d,u,a,b⟩,⟨e,v,c,f⟩⟩ := hz
      have hd := (mem_filter.mp u).1
      have he := (mem_filter.mp v).1
      have eq := sel.cells d hd e he ((localCell (sel.unit _ hd) a b).trans
        (localCell (sel.unit _ he) c f).symm)
      exact (mem_filter.mp u).2 (eq.symm ▸ (mem_filter.mp v).2)
    have u := rankBound (live w h B) (live w h R) h2 h1 (by omega) (by omega) cover ub ur
    refine ⟨s+r,by omega,e.le,?_,tot.le⟩
    unfold Fits
    nlinarith [sq_nonneg (s-r)]
  · refine ⟨min w h,by omega,le_rfl,?_,by omega⟩
    unfold Fits
    rcases le_total w h with hw|hh
    · rw [min_eq_left hw, sub_self, mul_zero,zero_mul]; exact sq_nonneg _
    rw [min_eq_right hh, sub_self,mul_zero]; exact sq_nonneg _

end OddGrids

import Visibility
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

noncomputable section
namespace WaveGain
open Finset

open scoped Classical
variable {S : Type} [Fintype S] (F : Frame S) (D : S → Prop) {H : ℝ}

def Fails (H : ℝ) := ∃ z, Silent D z ∧ Dynamic H z ∧ Wave F z

omit [Fintype S] in
theorem field_abs (v : S → Tag) {x : S → ℝ} (h : Box H x) (i : S) :
    |field v x i| = if v i = none then 0 else x i := by
  have hn := zero_le_one.trans (h i).1
  unfold field signs
  rcases v i with _|b
  · simp [sign]
  · cases b <;> simp [sign,abs_of_nonneg hn]

theorem failures (hH : 1 ≤ H) :
    Fails F D H ↔ ∃ v, Candidate F v D ∧ cmp (OpenTop (edges F v)) (peak (edges F v)) H := by
  constructor
  · rintro ⟨z,hs,hd,h⟩
    obtain ⟨v,hv,hr⟩ := normalized F hH hs hd h
    exact ⟨v,hv,((range_test F v hH).mp hr).2⟩
  · rintro ⟨v,⟨⟨k,hk⟩,hv,h⟩,hr⟩
    obtain ⟨a,ha,hw⟩ := (range_test F v hH).mpr ⟨h,hr⟩
    have hp (i : S) := lt_of_lt_of_le zero_lt_one (ha i).1
    refine ⟨field v a,⟨⟨k,mt (field_zero v hp k).mp hk⟩,
      fun i hi => (field_zero v hp i).mpr (hv i hi)⟩,?_,hw⟩
    intro i j hi
    have hn := mt (field_zero v hp i).mpr hi
    rw [field_abs v ha, field_abs v ha, ite_eq_right hn]
    have hn0 := zero_le_one.trans hH
    apply le_trans _ (le_mul_of_one_le_right hn0 (ha i).1)
    split
    · exact hn0
    · exact (ha j).2

def signsToTest := univ.filter fun v => Candidate F v D

def Frontier (K : ℝ) (d : Prop) :=
  1 ≤ K ∧ ∀ h, 1 ≤ h → (Fails F D h ↔ cmp d K h)

theorem min_frontier (h : ¬ Observable F D) :
    ∃ u, Candidate F u D ∧ Frontier F D (peak (edges F u))
      (∀ v, Candidate F v D → peak (edges F v) = peak (edges F u) → OpenTop (edges F v)) := by
  obtain ⟨w,hw⟩ := (sensor_test F D).mp h
  obtain ⟨u,hu,hmin⟩ := exists_min_image (signsToTest F D) (fun v => peak (edges F v))
    ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have hU := (mem_filter.mp hu).2
  refine ⟨u,hU,one_le_peak _,?_⟩
  intro k hk
  rw [failures F D hk]
  constructor
  · rintro ⟨v,hv,hp⟩
    have hle : peak (edges F u) ≤ peak (edges F v) :=
      hmin v (mem_filter.mpr ⟨mem_univ _,hv⟩)
    refine ⟨hle.trans hp.1,fun hs => ?_⟩
    rcases hle.eq_or_lt with he|he
    · rw [he]
      exact hp.2 (hs v hv he.symm)
    · exact he.trans_le hp.1
  · intro hx
    rcases hx.1.eq_or_lt with he|he
    · have hn : ¬ (∀ v, Candidate F v D → peak (edges F v) = peak (edges F u) →
          OpenTop (edges F v)) := fun d => (hx.2 d).ne he
      push Not at hn
      obtain ⟨v,hv,hp,hn⟩ := hn
      exact ⟨v,hv,(hp.trans he).le,fun d => (hn d).elim⟩
    · exact ⟨u,hU,cmp_open _ he⟩


theorem unique_frontier {K J : ℝ} {d e : Prop} (h : Frontier F D K d)
    (g : Frontier F D J e) : K = J ∧ (d ↔ e) := by
  have eq (r : ℝ) (hr : 1 ≤ r) : cmp d K r ↔ cmp e J r :=
    (h.2 r hr).symm.trans (g.2 r hr)
  have same : K = J := by
    rcases lt_trichotomy K J with hj|hj|hj
    · obtain ⟨z,hz,hz1⟩ := exists_between hj
      exact (hz1.not_ge ((eq z (h.1.trans hz.le)).mp (cmp_open _ hz)).1).elim
    · exact hj
    · obtain ⟨z,hz,hz1⟩ := exists_between hj
      exact (hz1.not_ge ((eq z (g.1.trans hz.le)).mpr (cmp_open _ hz)).1).elim
  refine ⟨same,?_⟩
  subst J
  apply not_iff_not.mp
  simpa [cmp] using (eq K h.1)

end WaveGain

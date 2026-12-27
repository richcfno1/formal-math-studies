import Clock

noncomputable section
namespace WaveGain
open Finset

open scoped Classical

def pilot (r : ℝ) (i : Point) :=
  if sensors i then 0 else if i = (t1,false) then -r else if i = (t0,true) then -1 else 1

theorem pilot_silent (r : ℝ) : Silent sensors (pilot r) := by
  refine ⟨⟨(t3,false),?_⟩,fun i hi => by simp [pilot,hi]⟩
  simp [pilot,sensors,t0,t1,t2,t3]

theorem pilot_dynamic {r H : ℝ} (hr : 1 ≤ r) (hH : r ≤ H) : Dynamic H (pilot r) := by
  have hn : 0 ≤ r := by linarith
  have upper (j : Point) : |pilot r j| ≤ r := by
    unfold pilot
    split_ifs <;> simp [abs_of_nonneg hn, hn, hr]
  intro i j hi
  have low : 1 ≤ |pilot r i| := by
    unfold pilot at *
    split_ifs at hi ⊢ <;> simp_all [abs_of_nonneg hn]
  exact (upper j).trans (hH.trans (le_mul_of_one_le_right (hn.trans hH) low))

theorem pilot_wave {R u : ℝ} {d : Prop} (hr : 1 ≤ R)
    (hu : 0 < u) (h1 : u < 1) :
    Wave (demo R d) (pilot (R + if d then u else 0)) := by
  let w : Point → ℝ := fun i => if i.1 = t0 then u else if d then 1-u else 1
  have hp (i : Point) : 0 < w i := by
    unfold w
    split_ifs <;> linarith
  rw [compatible]
  intro i hi
  have h0 : 0 < R + if d then u else 0 := by split <;> linarith
  have hs : sensors i := by
    unfold pilot at hi
    by_contra hn
    rw [ite_eq_right hn] at hi
    split_ifs at hi <;> linarith
  have he : temporal (demo R d) (pilot (R + if d then u else 0)) i =
      ∑ j, w i * spatial (demo R d) (pilot (R + if d then u else 0)) i j := by
    rw [slice]
    obtain ⟨⟨a,b⟩,c⟩ := i
    cases a <;> cases b <;> cases c <;> simp [sensors,t0,t1,t2,t3] at hs
    all_goals
      by_cases hd : d <;>
        simp [temporal, demo, cylinder, clock, active, opposite, w, pilot, sensors,
          t0,t1,t2,t3,hd]
    ring
  rw [he]
  exact cone_necessary (fun _ => hp i)

/-- Every threshold R ≥ 1 and either endpoint type occur on a period-four two-site cylinder. -/
theorem sharp_cylinder (R : ℝ) (d : Prop) (hr : 1 ≤ R) :
    Frontier (demo R d) sensors R d := by
  refine ⟨hr,fun H _ => ⟨unavoidable hr,?_⟩⟩
  intro h
  have hu : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ R+(if d then u else 0) ≤ H := by
    by_cases hd : d
    · have hp := sub_pos.mpr (h.2 hd)
      obtain ⟨u,up,uh⟩ := exists_between (lt_min zero_lt_one hp)
      rw [lt_min_iff] at uh
      exact ⟨u,up,uh.1,by rw [ite_eq_left hd]; linarith [uh.2]⟩
    · exact ⟨1/2,by norm_num,by norm_num,by simp [hd,h.1]⟩
  obtain ⟨u,hp,hh,le⟩ := hu
  have hl : 1 ≤ R + if d then u else 0 := by split <;> linarith
  exact ⟨_,pilot_silent _,pilot_dynamic hl le,pilot_wave hr hp hh⟩

end WaveGain

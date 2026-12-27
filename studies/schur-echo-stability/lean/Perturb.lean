import Continuity

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}
open Filter Topology
variable {f g l : ℝ → ℕ → ℝ}

def move (m w : ℕ → ℝ) (t : ℝ) (i : ℕ) := m i + t * w i

def response (R w : ℕ → ℝ) (j : ℕ) (a : ℕ → ℝ) :=
  form w (P R (j+1)) (Q a j) (j+1) j / D a j

theorem base (m w : ℕ → ℝ) : move m w 0 = m := by
  funext i
  simp [move]

theorem local_decode (hr : Caps R n) (ha : Fit m R n) (hw : Weights w) :
    ContinuousPath (fun t => solve (move m w t) n) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), Fit (move m w t) (solve (move m w t) n) n := by
  apply path_regular
  · intro i
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  · intro t
    simp [move,hw.1,ha.1]
  · rw [base]
    exact positive_of_fit ha (inside hr (cap_box hr))

theorem interior (hr : Caps R n) (ha : Fit m R n) (hw : Weights w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i < n,
      0 < solve (move m w t) n i ∧ solve (move m w t) n i < 1 := by
  simp only [← mem_range]
  apply (eventually_all_finset _).mpr
  intro i hi
  have hc := (local_decode hr ha hw).1 i
  have hb : solve (move m w 0) n i = R i := by
    rw [base]
    exact inverse_prefix ha (inside hr (cap_box hr)) i (mem_range.mp hi)
  obtain ⟨hp,hu⟩ := hr i (mem_range.mp hi)
  rw [← hb] at hp hu
  exact (continuousAt_const.eventually_lt hc hp).and (hc.eventually_lt continuousAt_const hu)

theorem inward (hr : Caps R n) (ha : Fit m R n) (hw : Weights w) (he : 0 ≤ ε)
    (hb : Fit (move m w ε) b n) (hg : ∀ i < n, 0 < b i ∧ b i < 1) : Box R b n := by
  intro i hi
  have hh : i+1 ≤ n := hi
  have hd : 0 < D b i := by
    apply dpos
    intro j hj
    obtain ⟨hp,hq⟩ := hg j (by omega)
    rwa [abs_of_pos hp]
  have hc := directed (ε := ε) (w := w) (shorter ha hh) (shorter hb hh)
  have hp : 0 ≤ (R i - b i) * D b i := by
    rw [hc]
    exact mul_nonneg he (form_nonneg hw.2
      (fun k => (coeff_nonneg (n := i+1) (a := R)
        (fun j hj => (hr j (by omega)).1.le) k).1)
      (fun k => (coeff_nonneg (n := i) (a := b)
        (fun j hj => (hg j (by omega)).1.le) k).2) _ _)
  rw [abs_of_pos (hg i hi).1]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hp hd)

theorem near_admissible (hr : Caps R n) (ha : Fit m R n) (hw : Weights w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Admissible R (move m w t) n := by
  have ho := ((local_decode hr ha hw).2.and (interior hr ha hw)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (ho.and ht).mono fun _ ⟨⟨hb,hg⟩,hp⟩ => admitted hr hb (inward hr ha hw hp.le hb hg)

end Echo

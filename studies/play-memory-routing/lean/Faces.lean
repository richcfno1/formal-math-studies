import Search

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Grid

open Clock
namespace Setup
variable (D : Setup ι) {w : List ℝ}

theorem valid (h : w ∈ D.candidates) : D.ok w := by
  classical
  exact (Finset.mem_filter.mp h).2

theorem integral_word (h : w ∈ D.candidates) : ∀ z ∈ w, whole z := by
  classical
  exact D.letters (n := D.cs.length) (Finset.mem_filter.mp h).1

variable [Fintype ι] {g : ι → ℝ} {c : ℝ}

def best (g : ι → ℝ) (c : ℝ) (w : List ℝ) :=
  D.ok w ∧ ∀ v, D.ok v → D.score g c v ≤ D.score g c w

theorem face (hw : D.best g c w) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    D.score g c (w.map (snap t)) = D.score g c w := by
  obtain ⟨A,ha⟩ := prescribed (D.samples w) ht ht'
  have hb (s : ℝ) (hs : s ∈ A.nodes) := hw.2 _ (D.rounded (A.live s hs).1 hw.1)
  refine le_antisymm (hb t ha) (le_of_not_gt ?_)
  intro h
  have hh := Finset.sum_lt_sum (s := A.nodes)
    (fun s hs => mul_le_mul_of_nonneg_left (hb s hs) (A.live s hs).2.2.le)
    ⟨t,ha,mul_lt_mul_of_pos_left h (A.live t ha).2.2⟩
  rw [D.exact A g c,← Finset.sum_mul,A.total,sub_zero,one_mul] at hh
  exact lt_irrefl _ hh

theorem face_iff (hw : D.ok w) :
    D.best g c w ↔ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ u ∈ D.candidates, D.score g c u ≤ D.score g c (w.map (snap t)) := by
  constructor
  · intro h t ht ht' u hu
    rw [D.face h ht ht']
    exact h.2 _ (D.valid hu)
  intro h
  refine ⟨hw,?_⟩
  intro u hu
  obtain ⟨s,hs,_,hb⟩ := D.rounded_better g c u
  obtain ⟨A⟩ := available (D.samples w) zero_lt_one
  have hm := Finset.sum_le_sum (s := A.nodes) fun t ht =>
    mul_le_mul_of_nonneg_left (hb.trans (h t (A.live t ht).1 (A.live t ht).2.1
      _ (D.candidate hs hu))) (A.live t ht).2.2.le
  rw [D.exact A g c,← Finset.sum_mul,A.total,sub_zero,one_mul] at hm
  exact hm

theorem no_hidden_ties (hw : w ∈ D.candidates)
    (h : ∀ v ∈ D.candidates, v ≠ w → D.score g c v < D.score g c w) :
    D.best g c w ∧ ∀ v, D.ok v → v ≠ w → D.score g c v < D.score g c w := by
  have ub (v : List ℝ) (hv : D.ok v) : D.score g c v ≤ D.score g c w := by
    obtain ⟨t,ht,_,hb⟩ := D.rounded_better g c v
    refine hb.trans ?_
    by_cases he : v.map (snap t) = w
    · rw [he]
    exact (h _ (D.candidate ht hv) he).le
  refine ⟨⟨D.valid hw,ub⟩,?_⟩
  intro v hv hn
  by_contra! hle
  have he : D.best g c v := ⟨hv,fun u hu => (ub u hu).trans hle⟩
  have hh (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : v.map (snap t) = w := by
    by_contra hne
    have ha := h _ (D.candidate ht hv) hne
    rw [D.face he ht ht'] at ha
    exact ha.not_ge hle
  apply hn
  have aux : ∀ v' w' : List ℝ, (∀ t, 0 < t → t ≤ 1 → v'.map (snap t) = w') → v' = w' := by
    intro v'
    induction v' with
    | nil => exact fun _ h' => h' 1 one_pos le_rfl
    | cons a v' ih =>
      intro w' h'
      cases w' with
      | nil => simpa using h' 1 one_pos le_rfl
      | cons b w' =>
        have ha (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :=
          List.cons.inj (h' t ht ht')
        obtain ⟨A⟩ := available ({a} : Finset ℝ) zero_lt_one
        refine congrArg₂ List.cons ?_ (ih _ fun t ht ht' => (ha t ht ht').2)
        have hb := Finset.sum_congr (s₁ := A.nodes) (s₂ := A.nodes) rfl
          (fun t ht => congrArg (fun z => A.wt t * z) (ha t (A.live t ht).1 (A.live t ht).2.1).1)
        simpa only [moment A (Finset.mem_singleton_self a),← Finset.sum_mul,A.total,
          sub_zero,one_mul] using hb
  exact aux _ _ hh

end Setup
end Grid
end Memory

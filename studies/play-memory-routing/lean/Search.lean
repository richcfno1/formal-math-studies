import Rounding
import Mathlib.Data.Int.Interval

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Grid

open Clock
namespace Setup
variable (D : Setup ι) {w : List ℝ}

def alphabet := (Finset.Icc D.a D.b).image (fun k : ℤ => (k:ℝ))

def words : ℕ → Finset (List ℝ)
  | 0 => {[]}
  | n+1 => D.alphabet.biUnion fun a => (words n).image (List.cons a)

theorem length_ok (h : D.ok w) : w.length = D.cs.length := by
  suffices ∀ {x cs w}, Legal x cs w → w.length = cs.length from this h.1
  intro x cs v hv
  induction hv with
  | stop => rfl
  | move _ _ ih => simp [ih]

theorem in_words {n : ℕ} (hl : w.length = n)
    (hw : ∀ z ∈ w, z ∈ D.alphabet) : w ∈ D.words n := by
  subst n
  induction w with
  | nil => simp [words]
  | cons x w ih =>
    rw [List.length_cons,words]
    exact Finset.mem_biUnion.mpr ⟨x,hw _ (by simp),Finset.mem_image.mpr
      ⟨w,ih (fun a ha => hw _ (by simp [ha])),rfl⟩⟩

theorem letters {n : ℕ} (h : w ∈ D.words n) : ∀ z ∈ w, whole z := by
  induction n generalizing w with
  | zero =>
    simp only [words, Finset.mem_singleton] at h
    simp [h]
  | succ n ih =>
    rw [words] at h
    obtain ⟨x,hx,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.forall_mem_cons.mpr ⟨⟨k,rfl⟩,ih hv⟩

open Classical in
def candidates := (D.words D.cs.length).filter D.ok

theorem candidate {t : ℝ} (ht : 0 < t) (hw : D.ok w) :
    w.map (snap t) ∈ D.candidates := by
  classical
  have h := D.rounded ht hw
  refine Finset.mem_filter.mpr ⟨D.in_words (D.length_ok h) ?_,h⟩
  intro a ha
  have hb := h.2.1 a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨k,hk⟩ := integral t b
  rw [hk] at hb ⊢
  exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨Int.cast_le.mp hb.1,
    Int.cast_le.mp hb.2⟩,rfl⟩

variable [Fintype ι]

def samples (w : List ℝ) := insert D.x (w.toFinset ∪ Finset.univ.image (D.R.run D.p w))

theorem exact (A : Rule (D.samples w) 0 1) (g : ι → ℝ) (c : ℝ) :
    ∑ t ∈ A.nodes, A.wt t * D.score g c (w.map (snap t)) = D.score g c w :=
  mean_score A D g c (by simp [samples]) (fun z hz => by simp [samples,hz])
    (fun i => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem rounded_better (g : ι → ℝ) (c : ℝ) (w : List ℝ) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ D.score g c w ≤ D.score g c (w.map (snap t)) := by
  obtain ⟨A⟩ := available (D.samples w) zero_lt_one
  obtain ⟨t,ht,hm⟩ := A.nodes.exists_max_image (fun t => D.score g c (w.map (snap t)))
    ⟨1,A.right⟩
  refine ⟨t,(A.live t ht).1,(A.live t ht).2.1,?_⟩
  have he := Finset.sum_le_sum (s := A.nodes) fun i hi =>
    mul_le_mul_of_nonneg_left (hm i hi) (A.live i hi).2.2.le
  rw [D.exact A g c,← Finset.sum_mul,A.total,sub_zero,one_mul] at he
  exact he

theorem maximum (g : ι → ℝ) (c : ℝ) (hw : D.ok w) :
    ∃ v ∈ D.candidates, ∀ u, D.ok u → D.score g c u ≤ D.score g c v := by
  obtain ⟨v,hv,hm⟩ := D.candidates.exists_max_image (D.score g c)
    ⟨_,D.candidate zero_lt_one hw⟩
  refine ⟨v,hv,?_⟩
  intro u hu
  obtain ⟨t,ht,_,he⟩ := D.rounded_better g c u
  exact he.trans (hm _ (D.candidate ht hu))

end Setup
end Grid
end Memory

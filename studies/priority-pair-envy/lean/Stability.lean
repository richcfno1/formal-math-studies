import Witness

/-! Bilateral robustness, with an exact stability law under symmetry. -/
noncomputable section
namespace Priority
open Finset

variable (L : Lottery) (N k : ℕ)

def flip : Lottery := ⟨L.ba,L.ab,L.hba,L.hab⟩

def both (z : ℝ) := Fair L N 1 z ∧ Fair (flip L) N 1 z

def cut := tri N fun i j => if i < k ∧ k ≤ j then L.ab i j + L.ba i j else 0

def bias := tri N fun i j => if i < k then L.ba i j - L.ab i j else 0

def apart := tri N fun i j => (L.ab i j + L.ba i j) * ((j : ℝ) - i)

def Blocks := ∀ i j, i ≤ j → j < N →
  L.ab i j = L.ba i j ∧ (i ≠ j → L.ab i j = 0)

theorem cut_eq : cut L N k = test L N 1 k (N+1) + test (flip L) N 1 k (N+1) := by
  unfold cut test
  rw [← tri_add]
  apply tri_congr
  intro i j hij hj
  simp only [row,flip,flag_yes (by omega : i < N+1),
    show (i < k ∧ j < N+1) = (i < k) by simp [show j < N+1 by omega]]
  by_cases hi : i < k
  · by_cases hk : j < k
    · rw [flag_yes hi,flag_yes hk,ite_eq_right (by omega)]; ring
    · rw [flag_yes hi,flag_no hk,ite_eq_left (by omega)]; ring
  · rw [flag_no hi,flag_no (by omega : ¬j < k),ite_eq_right (by omega)]; ring

theorem bias_eq : bias L N k = test L N 1 0 k := by
  apply tri_congr
  intro i j _ _
  unfold row flag
  by_cases h : i < k <;> simp [h]; ring

theorem bias_flip : bias (flip L) N k = -bias L N k := by
  simp only [bias,flip,tri,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  split <;> simp

theorem cut_bound {z : ℝ} (h : both L N z) (hk : k ≤ N) : cut L N k ≤ 2*z := by
  rw [cut_eq,two_mul]
  exact add_le_add
    (necessary _ _ _ _ h.1 _ _ hk le_rfl (by omega))
    (necessary _ _ _ _ h.2 _ _ hk le_rfl (by omega))

theorem bias_bound {z : ℝ} (h : both L N z) (hk : k ≤ N) : |bias L N k| ≤ z := by
  by_cases he : k = 0
  · have hs := h.1 (script 0 1) (fun _ => 0) (by simp)
      ⟨by simp,by simp⟩
    simpa [he,bias,tri,envy,entry,pay] using hs
  rw [abs_le,neg_le,← bias_flip,bias_eq,bias_eq]
  exact ⟨necessary _ _ _ _ h.2 _ _ (by omega) (by omega) (by omega),
    necessary _ _ _ _ h.1 _ _ (by omega) (by omega) (by omega)⟩

theorem mass_below_cut (i j : ℕ) (hi : i < k) (hk : k ≤ j) (hj : j < N) :
    L.ab i j + L.ba i j ≤ cut L N k := by
  let f (a b : ℕ) := if a < k ∧ k ≤ b then L.ab a b + L.ba a b else 0
  have h0 (a b) : 0 ≤ f a b := by
    unfold f
    split
    · exact add_nonneg (L.hab _ _) (L.hba _ _)
    · exact le_rfl
  rw [show L.ab i j + L.ba i j = f i j from (ite_eq_left ⟨hi,hk⟩).symm]
  apply le_trans (single_le_sum (f := fun a => f a j) (fun a _ => h0 a j)
    (mem_range.mpr (by omega : i < j+1)))
  exact single_le_sum (f := fun b => ∑ a ∈ range (b+1), f a b)
    (fun b _ => sum_nonneg fun a _ => h0 a b) (mem_range.mpr hj)

theorem off_zero (h : both L N 0) {i j : ℕ} (hi : i < j) (hj : j < N) :
    L.ab i j = 0 ∧ L.ba i j = 0 := by
  have hh := (mass_below_cut L N (i+1) i j (by omega) hi hj).trans
    (cut_bound L N _ h (by omega))
  constructor <;> linarith [L.hab i j,L.hba i j]

theorem diag_zero (h : both L N 0) (hk : k < N) : L.ab k k = L.ba k k := by
  have h0 (p : ℕ) (hp : p ≤ N) : bias L N p = 0 :=
    abs_nonpos_iff.mp (bias_bound _ _ _ h hp)
  have e : bias L N (k+1) - bias L N k = L.ba k k - L.ab k k := by
    simp only [bias,tri,← sum_sub_distrib]
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
    · rw [sum_eq_single_of_mem k (mem_range.mpr (by omega : k < k+1))]
      · simp
      · intro i hi hne
        have := mem_range.mp hi
        simp [show i < k + 1 by omega,show i < k by omega]
    · intro j hj hne
      apply sum_eq_zero
      intro i hi
      by_cases hki : i = k
      · have := mem_range.mp hi
        obtain ⟨ha,hb⟩ := off_zero _ _ h (by omega : i < j) (mem_range.mp hj)
        simp [ha,hb]
      · simp [show (i < k+1) = (i < k) by exact propext (by omega)]
  rw [h0 _ hk,h0 _ hk.le] at e
  linarith

theorem blocks_fair (h : Blocks L N) : Fair L N 1 0 := by
  apply sufficient _ _ _ zero_le_one le_rfl
  intro k p _ _ hkp
  apply le_trans (b := tri N (fun _ _ => 0)) _ (by simp [tri])
  apply tri_mono
  intro i j hi hj
  obtain ⟨hab,h0⟩ := h i j hi hj
  by_cases he : i = j
  · subst j
    rw [row,hab,show (i < k ∧ i < p) = (i < k) by exact propext (by omega)]
    exact le_of_eq (by ring)
  · simp [row,h0 he,←hab]

theorem block_rigidity : both L N 0 ↔ Blocks L N := by
  constructor
  · intro h i j hi hj
    rcases hi.eq_or_lt with rfl|hlt
    · exact ⟨diag_zero L N i h hj,fun he => (he rfl).elim⟩
    · obtain ⟨ha,hb⟩ := off_zero _ _ h hlt hj
      exact ⟨ha.trans hb.symm,fun _ => ha⟩
  · intro h
    refine ⟨blocks_fair _ _ h,blocks_fair _ _ ?_⟩
    intro i j hi hj
    obtain ⟨hab,h0⟩ := h i j hi hj
    exact ⟨hab.symm,fun he => hab.symm.trans (h0 he)⟩

theorem symmetric_iff (hs : L.ab = L.ba) {z : ℝ} (hz : 0 ≤ z) :
    both L N z ↔ ∀ r ≤ N, cut L N r ≤ 2*z := by
  constructor
  · exact fun h r hr => cut_bound L N r h hr
  intro h
  have hf : flip L = L := by
    cases L
    simp only at hs
    simp [flip,hs]
  have h1 : Fair L N 1 z := by
    apply sufficient _ _ _ zero_le_one hz
    intro r p hr hp hrp
    have hh := h r hr
    rw [cut_eq,hf] at hh
    apply le_trans _ (show test L N 1 r (N+1) ≤ z by linarith)
    apply tri_mono
    intro i j hi hj
    have hm := flag_mono (P := i < r ∧ j < p) (Q := i < r ∧ j < N+1)
      fun he => ⟨he.1,by omega⟩
    unfold row
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_left hm (L.hba i j)]
  exact ⟨h1,by rwa [hf]⟩

theorem count_cuts (i j n : ℕ) (w : ℝ) (hi : i ≤ j) :
    (∑ k ∈ range n, if i < k+1 ∧ k+1 ≤ j then w else 0) =
      w * ((min n j : ℕ) - (min n i : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : n < i
    · simp [min_eq_left (by omega : n ≤ j),min_eq_left h.le,
        min_eq_left (by omega : n+1 ≤ j),min_eq_left (by omega : n+1 ≤ i),show ¬i < n+1 by omega]
    by_cases h' : n < j
    · simp [min_eq_left h'.le,min_eq_right (by omega : i ≤ n),
        min_eq_right (by omega : i ≤ n+1),show i < n+1 by omega, show n+1 ≤ j by omega]
      ring
    · simp [min_eq_right (by omega : i ≤ n), min_eq_right (by omega : j ≤ n),
        min_eq_right (by omega : i ≤ n+1),min_eq_right (by omega : j ≤ n+1),
        show ¬n+1 ≤ j by omega]

theorem apart_eq (n : ℕ) : apart L (n+1) = ∑ r ∈ range n, cut L (n+1) (r+1) := by
  unfold apart cut tri
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm (s := range n)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have := mem_range.mp hj
  rw [count_cuts _ _ _ _ (by omega),min_eq_right (by omega : j ≤ n),
    min_eq_right (by omega : i ≤ n)]

theorem apart_bound (n : ℕ) {z : ℝ} (h : both L (n+1) z) :
    apart L (n+1) ≤ n * (2*z) := by
  rw [apart_eq]
  simpa using sum_le_sum (s := range n)
    (fun r hr => cut_bound L (n+1) (r+1) h (by have := mem_range.mp hr; omega))

def spaced (n : ℕ) : Lottery :=
  let f (i j : ℕ) : ℝ := if i = 0 ∧ j = n then 1 else 0
  have h : ∀ i j, 0 ≤ f i j := by intro i j; unfold f; split <;> norm_num
  ⟨f,f,h,h⟩

theorem spaced_eval (n : ℕ) (f : ℕ → ℕ → ℝ) :
    tri (n+1) (fun i j => ((spaced n).ab i j + (spaced n).ba i j)*f i j) = 2*f 0 n := by
  rw [tri,sum_eq_single_of_mem n (by simp)]
  · rw [sum_eq_single_of_mem 0 (by simp)]
    · norm_num [spaced]
    · intro i _ hi
      simp [spaced,hi]
  · intro j _ hj
    simp [spaced,hj]

theorem apart_sharp (n : ℕ) :
    both (spaced n) (n+1) 1 ∧ size (spaced n) (n+1) = 2 ∧
      apart (spaced n) (n+1) = n * (2*1) := by
  refine ⟨(symmetric_iff _ _ rfl zero_le_one).mpr ?_,?_,?_⟩
  · intro r _
    apply le_trans (b := size (spaced n) (n+1))
    · apply tri_mono
      intro i j _ _
      split
      · exact le_rfl
      · exact add_nonneg ((spaced n).hab _ _) ((spaced n).hba _ _)
    · simpa [size] using (spaced_eval n (fun _ _ => 1)).le
  · simpa [size] using spaced_eval n (fun _ _ => 1)
  · rw [apart,spaced_eval]
    simp [mul_comm]

end Priority

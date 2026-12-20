import Periodic

noncomputable section
namespace Cera
open Finset Filter Topology

variable {D : ℕ → ℕ} {i j k a : ℕ}

structure Tower (D : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < D i
  chain : ∀ i j, i ≤ j → D i ∣ D j
  large : ∀ j, ∃ k > j, 8*D j ≤ D k

theorem Ranked.tower {U : Sequence} {p : ℕ} (hr : Ranked U p) (hp : p.Prime)
    (hu : Valid U) : Tower hr.d := by
  refine ⟨hr.pos,fun _ _ h => hr.chain h,?_⟩
  intro j
  refine ⟨j+1+fac U (8*hr.d j),by omega,?_⟩
  exact (hr.escape hp hu (Nat.le_add_left _ _)).le

theorem Tower.contract_at (h : Tower D) (hij : i ≤ j) (hk : j < k) (h₁ : 8*D j ≤ D k) :
    ∀ x : ℝ, (∑ n ∈ range (D j), misses D i j n) ≤ x * D j →
      ∑ n ∈ range (D k), misses D i k n ≤ (x*(3/4)) * D k := by
  obtain ⟨a,ha⟩ := h.chain j k hk.le
  rw [mul_comm] at ha
  have h₂ : 8 ≤ a := Nat.le_of_mul_le_mul_right (ha ▸ h₁) (h.pos j)
  have h₃ (n : ℕ) (hn : n ∈ range (D j)) :
      ∑ r ∈ range a, misses D i k (r*D j+n) ≤ 3/4*a*misses D i j n := by
    apply last_blocks (mark_nonneg _) h₂
    · intro r
      exact (misses_mono hk.le _ _).trans_eq (misses_period h.chain i j r n)
    · intro r hr ht
      exact hit_kills (hij.trans hk.le) (by rw [ha];exact hit_block (h.pos j) (mem_range.mp hn) hr ht)
  intro x hx
  rw [ha,blocks,sum_comm]
  refine (sum_le_sum h₃).trans ?_
  rw [← mul_sum,Nat.cast_mul]
  calc
    _ ≤ 3/4*a*(x*D j) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

theorem Tower.contract (h : Tower D) (hij : i ≤ j) :
    ∃ k > j, ∀ x : ℝ, (∑ n ∈ range (D j), misses D i j n) ≤ x * D j →
      ∑ n ∈ range (D k), misses D i k n ≤ (x*(3/4)) * D k := by
  obtain ⟨k,hk,h₁⟩ := h.large j
  exact ⟨k,hk,h.contract_at hij hk h₁⟩

theorem Tower.geometric (h : Tower D) (i r : ℕ) :
    ∃ j ≥ i, ∑ n ∈ range (D j), misses D i j n ≤ (3/4:ℝ)^r*D j := by
  induction r with
  | zero =>
    refine ⟨i,le_rfl,?_⟩
    simpa only [card_range,nsmul_eq_mul,pow_zero,one_mul,mul_one] using
      sum_le_card_nsmul (range (D i)) (misses D i i) 1 (fun _ _ => mark_le_one _)
  | succ r ih =>
    obtain ⟨j,hj,he⟩ := ih
    obtain ⟨k,hk,hf⟩ := h.contract hj
    exact ⟨k,hj.trans hk.le,by rw [pow_succ];exact hf _ he⟩

theorem Tower.transfer (h : Tower D) (i j N : ℕ) (hn : D j ≤ N) {ε : ℝ}
    (hε : 0 < ε) (he : ∑ n ∈ range (D j), misses D i j n ≤ ε/2*D j) :
    ∑ n ∈ range N, misses D i j n ≤ ε*N := by
  let a := N/D j+1
  have ha : N ≤ a*D j := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ N (h.pos j)).le
  have hb : a*D j ≤ 2*N := by
    unfold a
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self N (D j)
    omega
  have hc : (a:ℝ)*D j ≤ 2*N := by exact_mod_cast hb
  calc
    _ ≤ ∑ n ∈ range (a*D j), misses D i j n :=
      sum_le_sum_of_subset_of_nonneg (range_mono ha) (fun _ _ _ => mark_nonneg _)
    _ = a * ∑ n ∈ range (D j), misses D i j n := by
      rw [blocks];simp_rw [misses_period h.chain,sum_const,card_range,nsmul_eq_mul]
    _ ≤ a*(ε/2*D j) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hc hε.le]

theorem Tower.tail (h : Tower D) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ i, ∀ N ≥ D j, ∑ n ∈ range N, misses D i j n ≤ ε*N := by
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (3/4:ℝ) < 1 by norm_num)
  obtain ⟨j,hj,he⟩ := h.geometric i r
  exact ⟨j,hj,fun N hn => h.transfer i j N hn hε
    (he.trans (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg _)))⟩

def shortfall (D : ℕ → ℕ) (K r n : ℕ) :=
  mark ((∑ i ∈ range r, hit (D i) n) < K)

theorem Tower.frequent (h : Tower D) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r B, ∀ N ≥ B, ∑ n ∈ range N, shortfall D K r n ≤ ε*N := by
  induction K generalizing ε with
  | zero =>
    refine ⟨0,0,?_⟩
    intro N _
    simp [shortfall,mark]
    positivity
  | succ K ih =>
    obtain ⟨i,B,h₁⟩ := ih (show 0 < ε/2 by positivity)
    obtain ⟨j,hj,h₂⟩ := h.tail i (show 0 < ε/2 by positivity)
    refine ⟨j+1,B+D j,?_⟩
    intro N hn
    have h₃ (n : ℕ) : shortfall D (K+1) (j+1) n ≤ shortfall D K i n + misses D i j n := by
      apply mark_union
      rw [← sum_range_add_sum_Ico _ (show i ≤ j+1 by omega)]
      omega
    refine (sum_le_sum (s:=range N) fun n _ => h₃ n).trans ?_
    rw [sum_add_distrib]
    linarith only [h₁ N (by omega),h₂ N (by omega)]

end Cera

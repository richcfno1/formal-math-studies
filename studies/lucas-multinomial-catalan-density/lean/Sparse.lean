import Sieve

noncomputable section
namespace Cera
open Finset Filter Topology

def sparse (B : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∑ i ∈ range N, mark (B i) ≤ ε*N

def count (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((range N).filter fun n => P (n+1)).card

def DensityOne (P : ℕ → Prop) : Prop :=
  Tendsto (fun N => (count P N : ℝ) / N) atTop (𝓝 1)

variable {A B : ℕ → Prop}

theorem sparse_empty (h : ∀ i, ¬B i) : sparse B := by
  intro ε hε
  refine ⟨0,?_⟩
  intro N _
  simp_rw [fun n => mark_no (h n),sum_const_zero]
  positivity

theorem sparse.mono (ha : sparse A) (h : ∀ n, B n → A n) : sparse B := by
  intro ε hε
  obtain ⟨N,hN⟩ := ha ε hε
  exact ⟨N,fun m hm => (sum_le_sum fun i _ => mark_mono (h i)).trans (hN m hm)⟩

theorem sparse.union (ha : sparse A) (hb : sparse B) :
    sparse (fun n => A n ∨ B n) := by
  intro ε hε
  obtain ⟨M,hM⟩ := ha (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := hb (ε/2) (by positivity)
  refine ⟨M+N,?_⟩
  intro m hm
  have h (i : ℕ) : mark (A i ∨ B i) ≤ mark (A i) + mark (B i) := mark_union id
  apply (sum_le_sum fun i _ => h i).trans
  rw [sum_add_distrib]
  linarith only [hM m (by omega),hN m (by omega)]

theorem sparse_bound (P : ℕ → ℕ → Prop) (h : ∀ p, sparse (P p)) (H : ℕ) :
    sparse (fun n => ∃ p < H, P p n) := by
  induction H with
  | zero => exact sparse_empty (by simp)
  | succ H ih =>
    apply (ih.union (h H)).mono
    rintro n ⟨p,hp,hpn⟩
    by_cases he : p=H
    · exact Or.inr (he ▸ hpn)
    · exact Or.inl ⟨p,by omega,hpn⟩

theorem Tower.sparse (D : ℕ → ℕ) (ht : Tower D) (K : ℕ) :
    sparse (fun n => ¬credit D K n) := by
  intro ε hε
  obtain ⟨r,B,h⟩ := ht.frequent K hε
  refine ⟨B,?_⟩
  intro N hN
  apply le_trans _ (h _ hN)
  exact sum_le_sum fun n _ => mark_mono fun hn =>
    lt_of_not_ge fun he => hn ⟨r,he⟩

theorem count_comp (P : ℕ → Prop) (N : ℕ) :
    (count P N:ℝ) + ∑ i ∈ range N, mark (¬P (i+1)) = N := by
  classical
  have h : (count P N:ℝ) = ∑ i ∈ range N, mark (P (i+1)) := by
    unfold count mark
    rw [sum_boole]
  rw [h,← sum_add_distrib]
  have he (i : ℕ) : mark (P (i+1))+mark (¬P (i+1)) = 1 := by
    by_cases hh : P (i+1) <;> simp [mark,hh]
  simp_rw [he,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem density_of_sparse (hs : sparse (fun n => ¬A n)) : DensityOne A := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨B,hB⟩ := hs ((1-a)/4) (by linarith)
    apply eventually_atTop.mpr
    refine ⟨B+1,?_⟩
    intro N hN
    have h₁ := hB (N+1) (by omega)
    rw [sum_range_succ',Nat.cast_succ] at h₁
    have h₂ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have h₃ : 0 < (N:ℝ) := by linarith
    apply (lt_div_iff₀ h₃).mpr
    linarith only [h₁,count_comp A N,mark_nonneg (¬A 0),ha,
      mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr h₂)]
  · intro a ha
    apply eventually_atTop.mpr
    refine ⟨1,?_⟩
    intro N hN
    have h₁ : 0 < (N:ℝ) := by exact_mod_cast hN
    apply (div_lt_iff₀ h₁).mpr
    have h₂ : 0 ≤ ∑ i ∈ range N, mark (¬A (i+1)) :=
      sum_nonneg fun i _ => mark_nonneg _
    linarith only [count_comp A N,h₂,mul_lt_mul_of_pos_right ha h₁]

end Cera

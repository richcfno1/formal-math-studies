import Filling
/-! Descending from all machines to a single one. At each cardinality
either a low outside residual allows an exchange, or the history below
the cut is charged to the corresponding offline quota. -/

noncomputable section
namespace Reserve
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {a x y z : ι → ℝ} {β γ : ℕ → ℝ} {S T : Finset ι} {i : ι}
variable {t u w : ℝ} {k n : ℕ}

variable {h : List (Job ι)}

def Floor (a : ι → ℝ) (β : ℕ → ℝ) (x : ι → ℝ) :=
  ∀ S : Finset ι, tail a β S.card ≤ amt x S

def Witnesses (a : ι → ℝ) (β : ℕ → ℝ) (x : ι → ℝ) :=
  ∀ k ≤ Fintype.card ι, ∃ S : Finset ι, S.card = k ∧ amt x S ≤ tail a β k

theorem floor_of_charge (a : ι → ℝ) (hb : Profile β) (x : ι → ℝ)
    (ht : tail a β (Fintype.card ι) ≤ total x)
    (hc : ∀ (S : Finset ι) (t : ℝ), (∀ i ∉ S, t ≤ x i) →
      deficit x t ≤ deficit a t + quota β S.card) :
    Floor a β x := by
  suffices ∀ k ≤ Fintype.card ι, ∀ S : Finset ι, S.card = k → tail a β k ≤ amt x S from
    fun S => this _ (card_le_univ S) S rfl
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self =>
    intro S hs
    rw [eq_univ_of_card S hs]
    exact ht
  | of_succ k hk ih =>
    intro S hs
    by_cases ho : ∀ i ∉ S, height a β k ≤ x i
    · have hu := hc S _ ho
      have hv := deficit_bound x (height a β k) S
      rw [hs] at hu hv
      linarith only [hu,hv,height_eq a hb hk]
    · push Not at ho
      obtain ⟨i,hi,hl⟩ := ho
      have hu := ih (insert i S) (by rw [card_insert_of_notMem hi,hs])
      rw [amt_insert _ hi] at hu
      rw [tail_step _ _ hk]
      linarith only [hu,hl]

theorem water_floor (a : ι → ℝ) (hb : Profile β) (hf : Feasible β h) :
    Floor a β (residual (water a) a h) := by
  apply floor_of_charge a hb _ (total_bound (water a) a hf)
  rw [state_eq]
  intro S t ho
  exact (deficit_charge a h S t ho).trans (add_le_add_right (pressure_bound hf S) _)

def envelope (a : ι → ℝ) (β : ℕ → ℝ) (t : ℝ) :=
  (range (Fintype.card ι + 1)).sup' (nonempty_range_add_one)
    (fun k => (k:ℝ)*t - tail a β k)

theorem envelope_piece (a : ι → ℝ) (β : ℕ → ℝ) (t : ℝ)
    (hk : k ≤ Fintype.card ι) : (k:ℝ)*t - tail a β k ≤ envelope a β t :=
  le_sup' (fun j : ℕ => (j:ℝ)*t - tail a β j) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem envelope_attained (a : ι → ℝ) (β : ℕ → ℝ) (t : ℝ) :
    ∃ k ≤ Fintype.card ι, envelope a β t = (k:ℝ)*t - tail a β k := by
  obtain ⟨k,h,e⟩ := exists_mem_eq_sup' (s := range (Fintype.card ι + 1))
    nonempty_range_add_one (fun j : ℕ => (j:ℝ)*t - tail a β j)
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp h),e⟩

theorem floor_deficit (hf : Floor a β x) (t : ℝ) : deficit x t ≤ envelope a β t := by
  rw [deficit_eq]
  exact (sub_le_sub_left (hf (low x t)) _).trans
    (envelope_piece a β t (card_le_univ _))

theorem witnesses_deficit (hw : Witnesses a β x) (t : ℝ) :
    envelope a β t ≤ deficit x t := by
  obtain ⟨k,hk,he⟩ := envelope_attained a β t
  obtain ⟨S,hs,ht⟩ := hw k hk
  rw [he,← hs]
  rw [← hs] at ht
  exact (sub_le_sub_left ht _).trans (deficit_bound x t S)

theorem universal_upper (a : ι → ℝ) (hb : Profile β) (hf : Feasible β h) (t : ℝ) :
    deficit (residual (water a) a h) t ≤ envelope a β t :=
  floor_deficit (water_floor a hb hf) t

end Reserve

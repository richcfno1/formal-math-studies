import Payoff

/-! Half marginals admit a full box of attainable call prices in every
dimension. The room in this box tests the converse sign condition. -/

noncomputable section
namespace Risk
open Finset

variable {A B : Finset ℕ} {P Q : Expect} {p C D : VectorR} {i j n : ℕ}
variable {R S : Finset Line} {r u l : Line} {t x : ℝ}
variable {H : VectorR} {δ : ℝ}

def half : VectorR := fun _ => 1/2

def room (n : ℕ) (δ : ℝ) (H : VectorR) (j : ℕ) :=
  if j ≤ n then ((n:ℝ)-j)/2 - δ*j*((n:ℝ)-j) + H j else 0

structure Small (n : ℕ) (δ : ℝ) (H : VectorR) : Prop where
  zero : H 0 = 0
  last : H n = 0
  nn : ∀ j, 0 ≤ H j
  bound : ∀ j, H j ≤ δ

theorem room_end (h : Small n δ H) (hj : n ≤ j) : room n δ H j = 0 := by
  rcases hj.eq_or_lt with he|hl
  · subst j; simp [room,h.last]
  · simp [room,not_le.mpr hl]

theorem room_mean (h : Small n δ H) : room n δ H 0 = (n:ℝ)/2 := by
  simp [room,h.zero]

theorem room_slope (hj : j < n) :
    tail (room n δ H) j = 1/2 + δ*((n:ℝ)-2*j-1) + H j - H (j+1) := by
  rw [tail,room,room,ite_eq_left hj.le,ite_eq_left (by omega)]
  push_cast
  ring

theorem room_box (h : Small n δ H) (hδ : 0 ≤ δ) (hs : δ*((n:ℝ)+1) ≤ 1/2) (j : ℕ) :
    0 ≤ tail (room n δ H) j ∧ tail (room n δ H) j ≤ 1 := by
  rcases lt_or_ge j n with hj | hj
  · rw [room_slope hj]
    have hu : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
    have h₀ := mul_nonneg hδ (show (0:ℝ) ≤ j by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hu hδ
    constructor <;> linarith [h.bound j,h.bound (j+1),h.nn j,h.nn (j+1)]
  · rw [tail,room_end h hj,room_end h (by omega),sub_self]
    exact ⟨le_rfl,zero_le_one⟩

theorem sum_half (B : Finset ℕ) : (∑ i ∈ B, half i) = (B.card:ℝ)/2 := by
  simp [half]; ring

theorem room_valid (A : Finset ℕ) (h : Small A.card δ H) (hδ : 0 ≤ δ)
    (hs : δ*((A.card:ℝ)+1) ≤ 1/2) : Valid A half (room A.card δ H) := by
  refine ⟨(room_mean h).trans (sum_half A).symm,fun _ hj => room_end h hj,
    fun j => (room_box h hδ hs j).1,fun j => (room_box h hδ hs j).2,?_,?_⟩
  · intro j
    rcases lt_or_ge (j+1) A.card with hj | hj
    · rw [room_slope hj,room_slope (by omega)]
      push_cast
      linarith [h.nn j,h.nn (j+2),h.bound (j+1)]
    · exact le_trans (show tail (room A.card δ H) (j+1) ≤ 0 by
        rw [tail,room_end h hj,room_end h (by omega),sub_self]) (room_box h hδ hs j).1
  · intro B hB
    rw [sum_half,room_mean h]
    have he := card_le_card hB
    rcases he.eq_or_lt with hz|hl
    · rw [hz,room_end h le_rfl,zero_add]
    rcases (Nat.zero_le B.card).eq_or_lt with hz|hp
    · rw [← hz,room_mean h]; norm_num
    have h₀ : (1:ℝ) ≤ B.card := by exact_mod_cast hp
    have h₁ : (1:ℝ) ≤ A.card - (B.card:ℝ) := by
      have hh : (B.card:ℝ)+1 ≤ A.card := by exact_mod_cast hl
      linarith
    have h₂ := mul_le_mul_of_nonneg_left h₀ hδ
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hδ (show 0 ≤ (B.card:ℝ) by positivity))
    rw [room,ite_eq_left he]
    linarith [h.bound B.card]

def bump (n : ℕ) (δ : ℝ) (i : ℕ) := fun j => room n δ (fun _ => 0) j + δ * basis i j

theorem slack_size (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ*((n:ℝ)+1) ≤ 1/2 := by
  refine ⟨1/2/((n:ℝ)+1),by positivity,?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]

theorem bump_valid (hδ : 0 ≤ δ) (hs : δ*((A.card:ℝ)+1) ≤ 1/2)
    (hi : 0 < i) (hn : i < A.card) : Valid A half (bump A.card δ i) := by
  let H := fun j => δ*basis i j
  have hh : Small A.card δ H := by
    constructor
    · simp [H,basis,hi.ne]
    · simp [H,basis,hn.ne']
    · intro j
      simp only [H,basis]
      split_ifs <;> simp [hδ]
    · intro j
      simp only [H,basis]
      split_ifs <;> simp [hδ]
  have he : bump A.card δ i = room A.card δ H := by
    funext j
    simp only [bump,H,room,basis]
    split_ifs <;> first | ring1 | omega
  rw [he]
  exact room_valid _ hh hδ hs

end Risk

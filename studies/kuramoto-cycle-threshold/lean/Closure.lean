import Spectrum

open Real
open Finset
open scoped Classical
noncomputable section
namespace PhaseLock

variable {n : ℕ} {s r w : ℝ} {x u v : Fin n → ℝ}

def Load (x : Fin n → ℝ) (r : ℝ) := (∑ i, x i) = 0 ∧ ∀ i, |x i| ≤ r

def State (s : ℝ) (x : Fin n → ℝ) (w : ℝ) (u : Fin n → ℝ) :=
  (∀ i, |u i| ≤ arcsin s) ∧ (∑ i, u i) = w ∧ ∃ c : ℝ, ∀ i, sin (u i) = x i + c

def Locked (s : ℝ) (x : Fin n → ℝ) (w : ℝ) := ∃ u, State s x w u

def Robust (n : ℕ) (s r w : ℝ) :=
  ∀ x : Fin n → ℝ, Load x r → Locked s x w

def turn (x : Fin n → ℝ) (c : ℝ) := ∑ i, arcsin (x i + c)
def upper (s : ℝ) (x : Fin n → ℝ) (i : Fin n) := turn x (s - x i)

theorem flip_load (h : Load x r) : Load (-x) r := by
  simp only [Load, Pi.neg_apply, sum_neg_distrib, h.1, neg_zero, abs_neg]
  exact ⟨trivial,h.2⟩

theorem upper_flip (s : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    upper s (-x) i = -turn x (-s - x i) := by
  unfold upper turn
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by
    rw [Pi.neg_apply, Pi.neg_apply, ← arcsin_neg, show -x j + (s - -x i) =
      -(x j + (-s - x i)) by ring]

theorem bounds_of_state (hs : 0 ≤ s) (hs' : s ≤ 1) (h : State s x w u)
    {c : ℝ} (hc : ∀ i, sin (u i) = x i + c) (i : Fin n) :
    -s ≤ x i + c ∧ x i + c ≤ s ∧ arcsin (x i + c) = u i := by
  obtain ⟨ha,hb⟩ := abs_le.mp (h.1 i)
  have ht := arcsin_le_pi_div_two s
  rw [← hc i]
  refine ⟨?_, ?_, arcsin_sin (by linarith) (by linarith)⟩
  · have he := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ -arcsin s)
      (hb.trans ht) ha
    rwa [sin_neg, sin_arcsin (by linarith) hs'] at he
  · have he := sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht hb
    rwa [sin_arcsin (by linarith) hs'] at he

theorem state_unique (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : State s x w u)
    (hv : State s x w v) : u = v := by
  obtain ⟨a,ha⟩ := hu.2.2
  obtain ⟨b,hb⟩ := hv.2.2
  have h1 := bounds_of_state hs hs' hu ha
  have h2 := bounds_of_state hs hs' hv hb
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨i,mem_univ _⟩
  rcases lt_trichotomy a b with h|h|h
  · have hh : (∑ j, u j) < ∑ j, v j := by
      refine sum_lt_sum_of_nonempty ne fun j _ => ?_
      rw [← (h1 j).2.2, ← (h2 j).2.2]
      exact arcsin_lt_arcsin (by linarith [(h1 j).1]) (by linarith) (by linarith [(h2 j).2.1])
    rw [hu.2.1, hv.2.1] at hh
    exact lt_irrefl _ hh
  · exact hi (by rw [← (h1 i).2.2, ← (h2 i).2.2, h])
  · have hh : (∑ j, v j) < ∑ j, u j := by
      refine sum_lt_sum_of_nonempty ne fun j _ => ?_
      rw [← (h1 j).2.2, ← (h2 j).2.2]
      exact arcsin_lt_arcsin (by linarith [(h2 j).1]) (by linarith) (by linarith [(h1 j).2.1])
    rw [hu.2.1, hv.2.1] at hh
    exact lt_irrefl _ hh

theorem closure_test (hn : 0 < n) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hr : r ≤ s) (hx : Load x r) :
    Locked s x w ↔ ∀ i, w ≤ upper s x i ∧ -w ≤ upper s (-x) i := by
  constructor
  · rintro ⟨u,h⟩ i
    obtain ⟨c,hc⟩ := h.2.2
    have hh := bounds_of_state hs hs' h hc
    rw [upper_flip, neg_le_neg_iff, ← h.2.1]
    constructor
    · exact sum_le_sum fun j _ => by
        rw [← (hh j).2.2]
        exact arcsin_le_arcsin (by linarith [(hh i).2.1])
    · exact sum_le_sum fun j _ => by
        rw [← (hh j).2.2]
        exact arcsin_le_arcsin (by linarith [(hh i).1])
  · intro h
    have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
    obtain ⟨i,_,hi⟩ := exists_min_image univ x ne
    obtain ⟨j,_,hj⟩ := exists_max_image univ x ne
    have hab : -s - x i ≤ s - x j := by
      linarith [(abs_le.mp (hx.2 i)).1,(abs_le.mp (hx.2 j)).2]
    have hl := (h i).2
    rw [upper_flip, neg_le_neg_iff] at hl
    have hc : Continuous (turn x) := continuous_finsetSum univ fun k _ =>
      continuous_arcsin.comp (continuous_const.add continuous_id)
    obtain ⟨c,⟨h1,h2⟩,he⟩ := intermediate_value_Icc hab hc.continuousOn
      (show w ∈ Set.Icc _ _ from ⟨hl,(h j).1⟩)
    have hd (k : Fin n) : -s ≤ x k + c ∧ x k + c ≤ s := by
      constructor <;> linarith [hi k (mem_univ _),hj k (mem_univ _)]
    refine ⟨fun k => arcsin (x k + c), fun k => ?_, he, c, fun k => ?_⟩
    · exact abs_le.mpr ⟨by rw [← arcsin_neg]; exact arcsin_le_arcsin (hd k).1,
        arcsin_le_arcsin (hd k).2⟩
    · exact sin_arcsin (by linarith [(hd k).1]) (by linarith [(hd k).2] )

end PhaseLock

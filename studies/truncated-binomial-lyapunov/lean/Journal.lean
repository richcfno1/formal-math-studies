import Cutoff
import Mathlib.Data.Finset.Powerset

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

def choices (n m : ℕ) := (range n).powerset.filter (fun I => I.card≤m)

theorem count (n i : ℕ) : ((range n).powerset.filter (fun I => I.card=i)).card=n.choose i := by
  have e : ((range n).powerset.filter (fun I => I.card=i))=powersetCard i (range n) := by
    ext t
    simp [mem_powersetCard]
  rw [e,card_powersetCard,card_range]

theorem all_choices (n m : ℕ) : ((choices n m).card:ℝ)=Z n m := by
  have e := sum_card_fiberwise_eq_card_filter (range n).powerset (range (m+1)) Finset.card
  simp only [mem_range,Nat.lt_succ_iff,count] at e
  unfold choices Z w
  rw [←e,Nat.cast_sum]

theorem probability (n : ℕ) (b : i≤m) :
    (((choices n m).filter (fun I => I.card=i)).card:ℝ)/(choices n m).card = prob n m i := by
  have e : (choices n m).filter (fun I => I.card=i) =
      (range n).powerset.filter (fun I => I.card=i) := by
    ext t
    simp only [choices,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ b⟩,h.2⟩⟩
  rw [e,count,all_choices]
  rfl

def Conjecture33 := ∀ k : ℕ, 1≤k → Lyapunov (fun n => n/k)

theorem rate {κ : ℝ} (a : 1≤κ) :
    ∃ C : ℝ, 0<C ∧ Rate (cutoff κ) C := by
  rcases le_or_gt κ 2 with b|b
  · exact ⟨_,by norm_num,above a b⟩
  have t : 0<factor κ := by linarith [(factor_id b).1]
  have : 0<κ := by linarith
  exact ⟨_,by positivity,below b⟩

theorem real_cutoff {κ : ℝ} (a : 1≤κ) : Lyapunov (cutoff κ) := by
  obtain ⟨_,_,h⟩ := rate a
  exact sufficient h

theorem natural (a : 1≤k) : cutoff k=(fun n => n/k) := by
  funext n
  obtain ⟨_,u,v⟩ := floors (by exact_mod_cast a : 1≤(k:ℝ)) n
  have h : k*cutoff k n≤n := by exact_mod_cast u
  have g : n<k*(cutoff k n+1) := by exact_mod_cast v
  exact le_antisymm ((Nat.le_div_iff_mul_le a).mpr (by rwa [mul_comm]))
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul a).mpr (by rwa [mul_comm])))

theorem journal : Conjecture33 := by
  intro k h
  rw [←natural h]
  exact real_cutoff (by exact_mod_cast h)

end
end Bins

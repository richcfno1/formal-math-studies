import Speed
import CeraResult

noncomputable section
namespace Cera
open Finset Filter Topology

/-- A geometric decrease of the exceptional proportion as the sample size
crosses successive powers of B. -/
def PowerBound (E : ℕ → Prop) : Prop :=
  ∃ B : ℕ, 2 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
    ∀ r N : ℕ, B^(r+1) ≤ N →
      ∑ n ∈ range N, mark (E n) ≤ C*(3/4:ℝ)^r*N

variable {A B : ℕ → Prop} {P Q : ℤ} {U : Sequence} {l m : ℕ}

theorem power_empty (h : ∀ i, ¬B i) : PowerBound B := by
  refine ⟨2,le_rfl,1,by norm_num,?_⟩
  intro r N _
  simp_rw [fun n => mark_no (h n),sum_const_zero]
  positivity

theorem PowerBound.mono (ha : PowerBound A) (h : ∀ n, B n → A n) : PowerBound B := by
  obtain ⟨a,ha,c,hc,he⟩ := ha
  exact ⟨a,ha,c,hc,fun r N hN =>
    (sum_le_sum fun i _ => mark_mono (h i)).trans (he r N hN)⟩

theorem PowerBound.union (ha : PowerBound A) (hb : PowerBound B) :
    PowerBound (fun n => A n ∨ B n) := by
  obtain ⟨a,ha,c,hc,he⟩ := ha
  obtain ⟨b,hb,d,hd,hf⟩ := hb
  refine ⟨a+b,by omega,c+d,by positivity,?_⟩
  intro r N hN
  have h (i : ℕ) : mark (A i ∨ B i) ≤ mark (A i) + mark (B i) := mark_union id
  apply (sum_le_sum fun i _ => h i).trans
  rw [sum_add_distrib,add_mul,add_mul]
  exact add_le_add (he r N ((Nat.pow_le_pow_left (by omega) _).trans hN))
    (hf r N ((Nat.pow_le_pow_left (by omega) _).trans hN))

theorem power_finite (R : ℕ → ℕ → Prop) (h : ∀ p, PowerBound (R p)) (H : ℕ) :
    PowerBound (fun n => ∃ p < H, R p n) := by
  induction H with
  | zero => exact power_empty (by simp)
  | succ H ih =>
    apply (ih.union (h H)).mono
    rintro n ⟨p,hp,hpn⟩
    by_cases he : p=H
    · exact Or.inr (he ▸ hpn)
    · exact Or.inl ⟨p,by omega,hpn⟩

theorem Tower.power {D : ℕ → ℕ} {p : ℕ} (h : Tower D)
    (hb : BoundedJump D p) (K : ℕ) :
    PowerBound (fun n => ¬credit D K n) := by
  refine ⟨2+(8*p)^K*D 0,by omega,2*K+1,by positivity,?_⟩
  intro r N hN
  obtain ⟨i,hi,he⟩ := h.windows hb K r
  have hn : D i ≤ N := by
    calc
      _ ≤ _ := hi
      _ = ((8*p)^K)^(r+1) * D 0 := by rw [← pow_mul,← pow_mul,mul_comm (r+1)]
      _ ≤ ((8*p)^K)^(r+1) * (D 0)^(r+1) :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _)
      _ ≤ _ := by rw [← mul_pow];exact (Nat.pow_le_pow_left (by omega) _).trans hN
  have hh (n : ℕ) : mark (¬credit D K n) ≤ shortfall D K i n :=
    mark_mono fun hn => lt_of_not_ge fun h₀ => hn ⟨i,h₀⟩
  refine (sum_le_sum fun n _ => hh n).trans ((he _ hn).trans ?_)
  linarith only [show 0 ≤ (3/4:ℝ)^r * N by positivity]

theorem Regular.unpaid (h : Regular P Q U) (l m p : ℕ) :
    PowerBound (Cera.unpaid U l m p) := by
  by_cases hp : p.Prime ∧ Ranked U p
  · apply ((hp.2.tower hp.1 h.admissible.1).power
      (h.1.jump hp.1 hp.2) (fac U l*l+fac U m)).mono
    rintro n ⟨_,_,hn⟩
    exact hn
  · apply power_empty
    rintro n ⟨h₁,h₂,_⟩
    exact hp ⟨h₁,h₂⟩

theorem Regular.exceptions (h : Regular P Q U) (hl : 0 < l) (m : ℕ) :
    PowerBound (fun n => ¬multiple U l m n) := by
  apply (power_finite _ (h.unpaid l m) (fac U l+fac U m+1)).mono
  intro n hn
  exact Classical.byContradiction fun he =>
    hn ((h.admissible.1.multiple_iff _ _ _).mpr (h.admissible.cover hl he))

theorem quantitative (h : Regular P Q U) (L m : ℕ) :
    PowerBound (fun n => ∃ l : ℕ, 1 ≤ l ∧ l ≤ L ∧ ¬multiple U l m n) := by
  let R := fun l n => 1 ≤ l ∧ ¬multiple U l m n
  have hs (l : ℕ) : PowerBound (R l) := by
    by_cases hl : 0 < l
    · exact (h.exceptions hl m).mono fun _ he => he.2
    · exact power_empty fun _ he => hl he.1
  apply (power_finite R hs (L+1)).mono
  rintro n ⟨k,hk₁,hk₂,hk₃⟩
  exact ⟨k,by omega,hk₁,hk₃⟩

end Cera

import Witness

/-! Every downward step spoils at most one input residue when there is no upper wall. -/

namespace WeylWalk
open Step Finset

def falls : Word → ℕ
  | [] => 0
  | U :: w => falls w
  | D :: w => falls w + 1

theorem length_net (w : Word) : (w.length : ℤ) = net w + 2 * falls w := by
  induction w with
  | nil => simp [net,falls]
  | cons s w ih =>
    cases s <;> simp only [net,delta,List.length_cons,falls] <;> omega

def forbidden (p : ℕ) : Word → Finset ℕ
  | [] => ∅
  | U :: w => (forbidden p w).image fun i => (i+(p-1))%p
  | D :: w => insert 0 ((forbidden p w).image fun i => (i+1)%p)

theorem forbidden_card (p : ℕ) (w : Word) : (forbidden p w).card ≤ falls w := by
  induction w with
  | nil => simp [forbidden,falls]
  | cons s w ih =>
    cases s
    · exact card_image_le.trans ih
    · rw [forbidden,falls]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ih) 1)

variable {p i : ℕ} {w : Word}

theorem hits_residue (hp : p.Prime) (h : ¬ Alive p 0 w i) : i%p ∈ forbidden p w := by
  induction w generalizing i with
  | nil => simp [Alive,gain,hp.not_dvd_one] at h
  | cons s w ih =>
    rw [alive_cons hp] at h
    cases s with
    | U =>
      rw [forbidden]
      have ht := ih (i := i+1) (fun a => h ⟨by simp [weight,hp.not_dvd_one],a⟩)
      apply mem_image.mpr
      refine ⟨_,ht,?_⟩
      rw [Nat.mod_add_mod, show i+1+(p-1) = i+p by have := hp.pos;omega, Nat.add_mod_right]
    | D =>
      rw [forbidden]
      by_cases e : i%p = 0
      · exact mem_insert.mpr (Or.inl e)
      have ht := ih (i := i-1) (fun a => h ⟨fun hv => e (Nat.mod_eq_zero_of_dvd hv),a⟩)
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨_,ht, by rw [pred_residue hp.pos e,Nat.mod_mod]⟩

noncomputable def excluded (p : ℕ) (w : Word) : Finset ℕ := by
  classical
  exact (range p).filter (fun i => ¬ Alive p 0 w i)

theorem excluded_iff : i ∈ excluded p w ↔ i < p ∧ ¬Alive p 0 w i := by
  classical
  simp [excluded]

theorem excluded_card (hp : p.Prime) (w : Word) : (excluded p w).card ≤ falls w := by
  refine (card_le_card ?_).trans (forbidden_card p w)
  intro i hi
  obtain ⟨hl,h⟩ := excluded_iff.mp hi
  simpa only [Nat.mod_eq_of_lt hl] using hits_residue hp h

theorem minimum_mask (hp : p.Prime) (w : Word) :
    net w + 2 * (excluded p w).card ≤ (w.length : ℤ) := by
  have := excluded_card hp w
  rw [length_net]
  omega

theorem output_displacement (hp : p.Prime) {v : Word} (h : Tests p 0 w v)
    (hw : ∃ i < p, Alive p 0 w i) : net w = net v ∧ excluded p w = excluded p v := by
  obtain ⟨i,hi,ha⟩ := hw
  have hb := (agree_live (h i hi)).mp ha
  have he := (h i hi).2 ha
  have h1 := live_target hp ha
  have h2 := live_target hp hb
  refine ⟨by omega,?_⟩
  ext j
  rw [excluded_iff,excluded_iff]
  by_cases hj : j < p
  · rw [agree_live (h j hj)]
  simp [hj]

end WeylWalk

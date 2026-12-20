import Recursion
noncomputable section
namespace SQ

def seed (a b : Bool) : Word := fun j => if j=0 then a else b

variable {P : Test} {l m : ℕ}

theorem Local.weaken (h : Local P l) (he : l ≤ m) : Local P m :=
  ⟨h.unit,fun g => h.localize fun j hj => g j (hj.trans_le he)⟩

theorem mean_one (h : Local P 1) :
    μ t P = (P (seed false false)+P (seed true true))/2 := by
  have he (u : Word) : P u + swap P u = P (seed false false)+P (seed true true) := by
    have a : P u = P (seed (u 0) (u 0)) := by
      apply h.localize
      intro j hj
      have z : j=0 := by omega
      subst j
      rfl
    have b : swap P u = P (seed (!u 0) (!u 0)) := by
      apply h.localize
      intro j hj
      have z : j=0 := by omega
      subst j
      rfl
    rw [a,b]
    cases u 0 <;> simp [add_comm]
  have u := system_t.sum_means h h.swap_local he
  rw [(system_t.uniform_one h).2] at u
  linarith

theorem pull_inv (h : Local P l) (hl : l ≤ 3) :
    pull false 1 (pull false 1 P) = P := by
  funext u
  apply h.localize
  intro j hj
  have a : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases a with rfl | rfl | rfl
  · rfl
  · exact Bool.not_not _
  · rfl

theorem mean_t2_eq (h : Local P 2) :
    3*μ t P = (P (seed false false)+P (seed true true))/2 +
      2*μ t (pull false 1 P) := by
  have h0 : Local (pull false 0 P) 1 := by
    apply h.reduce
    intro j hj
    simp [pos]
    omega
  have h2 : pull false 2 P = swap (pull false 1 P) := by
    funext u
    apply h.localize
    intro j hj
    have a : j=0 ∨ j=1 := by omega
    rcases a with rfl | rfl
    · rfl
    · exact (Bool.not_not _).symm
  have e (a : Bool) : pull false 0 P (seed a a) = P (seed a a) := by
    apply h.localize
    intro j hj
    have b : j=0 ∨ j=1 := by omega
    rcases b with rfl | rfl <;> rfl
  have u := recurrence h false
  rw [h2,(system_t.uniform_one (h.pull_local false 1)).2,mean_one h0,e,e] at u
  change 3*μ t P = _ at u
  linarith

theorem mean_t2 (h : Local P 2) :
    μ t P = (3*P (seed false false)+2*P (seed false true)+
      2*P (seed true false)+3*P (seed true true))/10 := by
  have u := mean_t2_eq h
  have v := mean_t2_eq (h.pull_local false 1)
  have e (a : Bool) : pull false 1 P (seed a a) = P (seed a (!a)) := by
    apply h.localize
    intro j hj
    have b : j=0 ∨ j=1 := by omega
    rcases b with rfl | rfl <;> rfl
  rw [pull_inv h (by decide),e,e] at v
  simp only [Bool.not_true,Bool.not_false] at v
  linarith

theorem mean_x2 (h : Local P 2) :
    μ X P = (P (seed false false)+4*P (seed false true)+
      4*P (seed true false)+P (seed true true))/10 := by
  have u := recurrence h true
  have h0 : Local (pull true 0 P) 1 := by
    apply h.reduce
    intro j hj
    simp [pos]
    omega
  have h1 : Local (pull true 1 P) 1 := by
    apply h.reduce
    intro j hj
    simp [pos]
    omega
  have e0 (a : Bool) : pull true 0 P (seed a a) = P (seed a (!a)) := by
    apply h.localize
    intro j hj
    have b : j=0 ∨ j=1 := by omega
    rcases b with rfl | rfl <;> rfl
  have e1 (a : Bool) : pull true 1 P (seed a a) = P (seed (!a) a) := by
    apply h.localize
    intro j hj
    have b : j=0 ∨ j=1 := by omega
    rcases b with rfl | rfl <;> rfl
  have e2 : pull true 2 P = P := by
    funext u
    apply h.localize
    intro j hj
    have b : j=0 ∨ j=1 := by omega
    rcases b with rfl | rfl <;> rfl
  rw [mean_one h0,mean_one h1,e2,e0,e0,e1,e1] at u
  change 3*μ X P = _ at u
  simp only [Bool.not_true,Bool.not_false] at u
  linarith [mean_t2 h]

end SQ

import Witness
import Bounds

namespace Slow

variable {x y : List Nat} {k m r H : Nat}

theorem empty_layer (x : List Nat) : layer k r (0::x) ↔ layer k r x := by
  induction r generalizing x with
  | zero => simp [layer]
  | succ r ih =>
    rw [layer,layer]
    constructor
    · rintro f y ⟨t,q⟩ u
      exact f _ ⟨t,.skip 0 q⟩ ((ih _).mpr u)
    · rintro f y ⟨t,q⟩ u
      cases q with
      | skip _ q => exact f _ ⟨t,q⟩ ((ih _).mp u)

theorem empty_rank (x : List Nat) : remoteness k (0::x) = remoteness k x := by
  generalize e : remoteness k x = m
  rcases Nat.mod_two_eq_zero_or_one m with p|p
  · rw [show m=2*(m/2) by omega,even_rank] at e ⊢
    simpa only [evenSeen,empty_layer] using e
  · rw [show m=2*(m/2)+1 by omega,odd_rank] at e ⊢
    simpa only [oddFree,empty_layer] using e

theorem empty_critical (h : Critical k m x) : Critical k m (0::x) := by
  refine ⟨(empty_rank x).trans h.1,?_⟩
  rintro y t e
  cases t with
  | @cons a _ xs _ f g =>
    rw [show a=0 by omega] at e ⊢
    rw [empty_rank] at e
    rw [h.2 _ g e]

def family (r : Nat) := List.replicate r 0 ++ witness

theorem counterexamples (r : Nat) :
    (family r).length = r + 11 ∧ Critical 4 18 (family r) ∧ (family r).sum = 4*(18+1) := by
  induction r with
  | zero => exact ⟨rfl,example_critical,rfl⟩
  | succ r ih =>
    rw [show family (r+1)=0::family r by simp [family,List.replicate_succ]]
    exact ⟨by rw [List.length_cons,ih.1],empty_critical ih.2.1,by simpa using ih.2.2⟩

theorem height_after (t : Step k x y) (h : ∀ a ∈ x, a ≤ H) : ∀ a ∈ y, a ≤ H := by
  induction t with
  | nil => simp
  | skip a _ ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact ⟨h.1,ih h.2⟩
  | take a _ ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact ⟨Nat.le_of_succ_le h.1,ih h.2⟩

theorem few_tokens (small : ∀ y, ¬ Step k x y) (h : ∀ a ∈ x, a ≤ H) :
    x.sum ≤ (k-1)*H := by
  induction x generalizing k with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons]
    simp only [List.forall_mem_cons] at h
    cases a with
    | zero =>
      rw [Nat.zero_add]
      exact ih (fun _ t => small _ (.skip 0 t)) h.2
    | succ a =>
      cases k with
      | zero => exact (small _ (Step.ident _)).elim
      | succ k =>
        have u : ∀ y, ¬Step k xs y := fun _ t => small _ (.take a t)
        cases k with
        | zero => exact (u _ (Step.ident _)).elim
        | succ k =>
          have t := ih u h.2
          simp only [Nat.succ_sub_one] at t ⊢
          rw [Nat.succ_mul]
          omega

theorem residual (p : 0<k) (e : remoteness k x=m) (h : ∀ a ∈ x, a≤H) :
    x.sum ≤ k*m+(k-1)*H := by
  induction m generalizing x with
  | zero =>
    rw [labelled,Smith,ite_eq_left (by decide)] at e
    have u : ∀ y, ¬Step k x y := fun _ t => e.2 _ ⟨p,t⟩ (by rw [live]; trivial)
    simpa using few_tokens u h
  | succ m ih =>
    obtain ⟨y,l,w⟩ := descend e
    have t := ih w (height_after l.2 h)
    rw [← l.2.spend,Nat.mul_succ]
    omega

theorem bounds (p : 0<k) (h : Critical k m x) :
    k*m ≤ x.sum ∧ x.sum ≤ k*m+(k-1)*m ∧ ∀ a ∈ x, a≤m :=
  ⟨budget h.1,residual p h.1 (ceiling h),ceiling h⟩

end Slow

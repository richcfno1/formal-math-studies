import BlockSteps
import Factor

namespace Orient
variable {I K J : Type}

def leftPlan : Schedule (I ⊕ K) J → Schedule I J
  | [] => []
  | (Sum.inl i,A) :: s => (i,A) :: leftPlan s
  | (Sum.inr _,_) :: s => leftPlan s

def rightPlan : Schedule (I ⊕ K) J → Schedule K J
  | [] => []
  | (Sum.inl _,_) :: s => rightPlan s
  | (Sum.inr k,A) :: s => (k,A) :: rightPlan s

theorem valid_cons {s : Schedule I J} {t : I × (J → Bool)} :
    valid (t::s) ↔ (∃ j, t.2 j = true) ∧ valid s := by
  simp [valid]

theorem project_valid (s : Schedule (I ⊕ K) J) (hv : valid s) :
    valid (leftPlan s) ∧ valid (rightPlan s) := by
  induction s with
  | nil => exact ⟨by simp [leftPlan,valid],by simp [rightPlan,valid]⟩
  | cons t s ih =>
    obtain ⟨i,A⟩ := t
    obtain ⟨ht,hs⟩ := valid_cons.mp hv
    obtain ⟨l,r⟩ := ih hs
    cases i with
    | inl _ => exact ⟨valid_cons.mpr ⟨ht,l⟩,r⟩
    | inr _ => exact ⟨l,valid_cons.mpr ⟨ht,r⟩⟩

def joinPlan (s : Schedule I J) (t : Schedule K J) : Schedule (I ⊕ K) J :=
  (s.map (fun p => (Sum.inl p.1,p.2))) ++ (t.map (fun p => (Sum.inr p.1,p.2)))

theorem join_valid {s : Schedule I J} {t : Schedule K J}
    (hs : valid s) (ht : valid t) : valid (joinPlan s t) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact hs u hu
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ht u hu

theorem project_join (s : Schedule I J) (t : Schedule K J) :
    leftPlan (joinPlan s t) = s ∧ rightPlan (joinPlan s t) = t := by
  induction s with
  | nil =>
    induction t with
    | nil => exact ⟨rfl,rfl⟩
    | cons p t ih =>
      obtain ⟨k,A⟩ := p
      exact ⟨ih.1,congrArg (List.cons (k,A)) ih.2⟩
  | cons p s ih =>
    obtain ⟨i,A⟩ := p
    exact ⟨congrArg (List.cons (i,A)) ih.1,ih.2⟩

theorem join_covers {s : Schedule I J} {t : Schedule K J}
    (hs : ∀ i, ∃ p ∈ s, p.1 = i) (ht : ∀ k, ∃ p ∈ t, p.1 = k) :
    ∀ a, ∃ p ∈ joinPlan s t, p.1 = a := by
  rintro (i|k)
  · obtain ⟨⟨j,A⟩,hp,he⟩ := hs i
    exact ⟨(Sum.inl j,A),List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨_,hp,rfl⟩)),congrArg Sum.inl he⟩
  · obtain ⟨⟨j,A⟩,hp,he⟩ := ht k
    exact ⟨(Sum.inr j,A),List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨_,hp,rfl⟩)),congrArg Sum.inr he⟩

variable [DecidableEq I] [DecidableEq K]

theorem run_blocks (F : J → Family I) (G : J → Family K) (s : Schedule (I ⊕ K) J) :
    run (blocks F G) s = blocks (run F (leftPlan s)) (run G (rightPlan s)) := by
  induction s generalizing F G with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨i,A⟩ := p
    change run (step i A (blocks F G)) s = _
    cases i with
    | inl j =>
      rw [step_left]
      exact ih _ _
    | inr k =>
      rw [step_right]
      exact ih _ _

theorem common_factor [Fintype I] [Fintype K] (F : J → Family I)
    (G : J → Family K) (s : Schedule (I ⊕ K) J) :
    (common (run (blocks F G) s)).card =
      (common (run F (leftPlan s))).card * (common (run G (rightPlan s))).card := by
  rw [run_blocks,common_blocks,rect_card]

end Orient

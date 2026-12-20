import Selection

namespace Critical
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {X Y : H} {h m k : ℕ}

def drops : ℕ → ℕ → ℕ → List ℕ
  | 0,k,z => if k=0 then [z] else []
  | h+1,k,z =>
    if k=0 then [z] else
      (List.range (min k (freq z (h+1))+1)).flatMap fun d =>
        drops h (k-d) (target z (d*16^(h+1)))

def stage (Y : H) (h : ℕ) : H := fun i => max (min (witness i) h) (Y i)
def changed (Y : H) (h : ℕ) : D :=
  univ.filter fun i => stage Y h i < stage Y (h+1) i

theorem stage_ge (Y : H) (h : ℕ) : Y ≤ stage Y h := by
  intro i
  exact le_max_right _ _
theorem stage_zero (Y : H) : stage Y 0=Y := by ext; simp [stage]
theorem stage_top (e : Y≤witness) : stage Y 10=witness := by
  ext i
  rw [stage,min_eq_left (witness_cap i),max_eq_left (e i)]
theorem change_at (Y : H) (h : ℕ) (i : Fin 14) (m : i∈changed Y h) :
    stage Y (h+1) i=h+1 := by
  have k : stage Y h i < stage Y (h+1) i := (mem_filter.mp m).2
  unfold stage at k
  unfold stage
  omega
theorem stage_step (Y : H) (h : ℕ) :
    after (stage Y (h+1)) (changed Y h) = stage Y h := by
  ext i
  unfold after
  split
  · rename_i g
    have k : stage Y h i < stage Y (h+1) i := (mem_filter.mp g).2
    unfold stage at k ⊢
    omega
  rename_i g
  have k : ¬stage Y h i < stage Y (h+1) i := fun t => g (mem_filter.mpr ⟨mem_univ _,t⟩)
  unfold stage at k ⊢
  omega

theorem stage_weight (Y : H) (h : ℕ) :
    weight (stage Y h) + (changed Y h).card = weight (stage Y (h+1)) := by
  by_cases e : (changed Y h).card=0
  · have t := stage_step Y h
    rw [card_eq_zero.mp e] at t
    have u : stage Y (h+1)=stage Y h := by
      ext i
      simpa [after] using congrFun t i
    rw [e,u,add_zero]
  have g : Legal (changed Y h).card (stage Y (h+1)) (changed Y h) :=
    ⟨by omega,rfl,fun i m => by rw [change_at Y h i m]; omega⟩
  rw [← g.weight_eq,stage_step]

theorem stage_complete (e : weight (stage Y h) = weight Y+k) :
    code Y ∈ drops h k (code (stage Y h)) := by
  induction h generalizing k with
  | zero =>
    rw [stage_zero] at e
    have : k=0 := by omega
    simp [drops,this,stage_zero]
  | succ h ih =>
    rw [drops]
    by_cases q : k=0
    · have g : Y=stage Y (h+1) := by
        by_contra z
        have t := weight_lt (lt_of_le_of_ne (stage_ge _ _) z)
        omega
      rw [ite_eq_left q,← g]
      simp
    rw [ite_eq_right q]
    have l := stage_weight Y h
    have u : weight Y ≤ weight (stage Y h) := sum_le_sum (fun i _ => stage_ge Y h i)
    have t : changed Y h ⊆ level (stage Y (h+1)) (h+1) := fun i m =>
      mem_filter.mpr ⟨mem_univ _,change_at Y h i m⟩
    refine List.mem_flatMap.mpr ⟨(changed Y h).card,List.mem_range.mpr ?_,?_⟩
    · rw [(read_fields _ _).2]
      have := card_le_card t
      omega
    rw [← one_level (change_at Y h),target_code (fun i m => by
      rw [change_at Y h i m]
      omega),stage_step]
    apply ih
    omega

def initial : ℕ := 4*16^5 + 7*16^7 + 3*16^10
theorem initial_eq : initial=code witness := by decide +kernel
def starts := (List.range 9).flatMap fun r => drops 10 (r+1) initial

theorem starts_complete (h : Y<witness) (u : 90 ≤ weight Y) : code Y∈starts := by
  have s := weight_lt h
  rw [witness_size] at s
  refine List.mem_flatMap.mpr ⟨98-weight Y,List.mem_range.mpr (by omega),?_⟩
  rw [initial_eq,← stage_top h.le]
  apply stage_complete
  rw [stage_top h.le,witness_size]
  omega

end
end Critical

import Grid
namespace Minimum
open List
variable {b k m d x p : ℕ} {w : Word}

theorem prefix_run (hp : 0<p) (pk : 0<k) (f : ℕ → ℕ)
    (h : ∀ t, 0<t → t≤k → ∃ v : Word, v <+: w ∧ v.length+1=t*p ∧
      ∀ x', v.count x'+tick x x'=t*f x') : Run (x::w) k 0 p := by
  have e (t : ℕ) (pt : 0<t) (lt : t≤k) (j : ℕ) : freq (x::w) 0 (t*p) j=t*f j := by
    obtain ⟨v,g,l,c⟩ := h t pt lt
    rw [freq,drop_zero,←l,take_succ_cons,←prefix_iff_eq_take.mp g,count_cons]
    simp only [beq_iff_eq]
    exact c j
  apply cumulative.mpr
  obtain ⟨v,g,l,_⟩ := h k pk le_rfl
  have r := g.length_le
  refine ⟨hp,by simp;omega,?_⟩
  intro t ht j
  cases t with
  | zero => simp [freq]
  | succ t =>
    have a := e 1 (by decide) pk j
    rw [Nat.one_mul,Nat.one_mul] at a
    rw [a,e _ (by omega) ht]

theorem starts {b : ℕ} (m : ℕ) : replicate b 1 <+: stack b m (b+1) := by
  refine IsPrefix.trans (l₂:=stack b m 1) ?_ (nested (by omega) _ _)
  rw [stack,stack,nil_append,fill]
  exact ((prefix_append _ _).trans (prefix_append _ _)).trans (prefix_append _ _)

theorem run_one (b m : ℕ) : Run (1 :: stack b m (b+1)) (b+1) 0 1 := by
  apply prefix_run (by decide) (by omega) (tick 1)
  intro t pt ht
  cases t with
  | zero => omega
  | succ t =>
    have sub : replicate t 1 <+: replicate b 1 :=
      ⟨replicate (b-t) 1, by rw [←replicate_add,show t+(b-t)=b by omega]⟩
    refine ⟨_,sub.trans (starts m),by simp,?_⟩
    intro x
    rw [rep_count,Nat.succ_mul]

theorem run_more (hb : 3≤b) {u : ℕ} (hu : u≤m+1) :
    Run ((2+u)::stack b m (b+1)) (b+1) 0 (stepWidth b m u) := by
  have p : 0<stepWidth b m u := by unfold stepWidth;nlinarith
  apply prefix_run p (by omega) (fun x => base b m x+band 2 u x)
  intro t pt ht
  cases t with
  | zero => omega
  | succ t =>
    exact ⟨_, reached hu (by omega),stop_length hb (by omega) m u,stop_count (by omega) m u⟩

theorem extensions (hb : 3≤b) (hx : 1≤x) (ux : x≤m+3) :
    ∃ p i, i+(b+1)*p=(stack b m (b+1)).reverse.length+1 ∧
      Run ((stack b m (b+1)).reverse++[x]) (b+1) i p := by
  by_cases e : x=1
  · refine ⟨1,completion_forward.mp ?_⟩
    simpa [e,Completion] using run_one b m
  rw [show x=2+(x-2) by omega]
  refine ⟨stepWidth b m (x-2),completion_forward.mp ?_⟩
  simpa [Completion] using run_more (m:=m) (u:=x-2) hb (by omega)

theorem alphabet (hb : 3≤b) (m x : ℕ) :
    x ∈ stack b m (b+1) ↔ 1≤x ∧ x≤m+3 := by
  rw [←count_pos_iff]
  have e := total_count b m x
  constructor
  · intro h
    by_contra hn
    have a : base b m x+band 2 (m+1) x=0 := by
      simp [base,tick,band,show 1≠x by omega,show 2≠x by omega,show m+3≠x by omega,
        show ¬(2<x ∧ x≤2+m) by omega,show ¬(2<x ∧ x≤2+(m+1)) by omega]
    rw [a,Nat.mul_zero] at e
    omega
  · intro h
    have l : 1≤base b m x+band 2 (m+1) x := by
      by_cases t : x=1
      · simp [base,t,tick];omega
      by_cases j : x=2
      · simp [base,j,tick];omega
      have a : band 2 (m+1) x=1 := by unfold band;split <;> omega
      omega
    have q := Nat.mul_le_mul_left (b+1) l
    unfold tick at e
    split at e <;> omega
end Minimum

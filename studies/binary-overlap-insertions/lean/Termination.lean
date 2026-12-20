import Potential

namespace Overlap

def Stopped (w : Word) : Prop := ∀ p ≤ w.length, ∀ a, ¬ Free (ins w p a)

theorem greedy_unique {w u v : Word} (h : Greedy w u) (k : Greedy w v) : u = v := by
  obtain ⟨hu,p,a,hp,rfl,best⟩ := h
  obtain ⟨hv,q,b,hq,rfl,best'⟩ := k
  have l := best q b hq hv
  have r := best' p a hp hu
  have e := le_antisymm l.1 r.1
  have f := le_antisymm (l.2 e) (r.2 e.symm)
  rw [e,f]

theorem greedy_exists {w : Word} (h : ¬Stopped w) : ∃ v, Greedy w v := by
  classical
  unfold Stopped at h
  push Not at h
  obtain ⟨p,hp,a,ha⟩ := h
  let P (i : ℕ) := ∃ b, Free (ins w i b)
  let j := Nat.findGreatest P w.length
  have hj : j ≤ w.length := Nat.findGreatest_le _
  obtain ⟨b,hb⟩ := Nat.findGreatest_spec (P := P) hp ⟨a,ha⟩
  have dom (i : ℕ) (hi : i ≤ w.length) (c : Bool) (hc : Free (ins w i c)) : i ≤ j := by
    by_contra! lt
    exact Nat.findGreatest_is_greatest lt hi ⟨c,hc⟩
  by_cases h0 : Free (ins w j false)
  · exact ⟨_,h0,j,false,hj,rfl,fun i c hi hc => ⟨dom i hi c hc,by simp⟩⟩
  refine ⟨_,hb,j,b,hj,rfl,?_⟩
  intro i c hi hc
  refine ⟨dom i hi c hc,?_⟩
  rintro rfl
  cases c with
  | false => exact (h0 hc).elim
  | true => simp

theorem stops_by_potential {w : Word} (h : Free w) :
    ∃ n ≤ potential w, ∃ u : ℕ → Word, u 0 = w ∧ Run Greedy u n ∧ Stopped (u n) := by
  by_cases done : Stopped w
  · exact ⟨0,Nat.zero_le _,fun _ => w,rfl,⟨h,by simp⟩,done⟩
  obtain ⟨v,hv⟩ := greedy_exists done
  have lt := potential_down h (greedy_step hv)
  obtain ⟨n,hn,u,hu,run,stop⟩ := stops_by_potential hv.1
  refine ⟨n+1,by omega,fun i => Nat.casesOn i w u,rfl,⟨h,?_⟩,stop⟩
  intro i hi
  cases i with
  | zero => change Greedy w (u 0); rwa [hu]
  | succ i => exact run.2 i (by omega)
termination_by potential w

theorem all_seeds {w : Word} (h : Free w) :
    ∃ n ≤ 92, ∃ u : ℕ → Word, u 0 = w ∧ Run Greedy u n ∧ Stopped (u n) := by
  obtain ⟨n,hn,r⟩ := stops_by_potential h
  exact ⟨n,hn.trans (potential_le h),r⟩

end Overlap

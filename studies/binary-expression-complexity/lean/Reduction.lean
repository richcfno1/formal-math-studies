import Trace

noncomputable section
namespace Campbell
open scoped Classical


variable {b d x y n c i j r s : ℕ}

theorem Reduced.sum_many (h : Reduced b d x i) (v : Reduced b d y j) (hd : Safe b d)
    (hx : 3≤x) (hy : 2≤y) : Reduced b d (x+y) (i+j) := by
  obtain ⟨t,r,ht,hm,hn,hr⟩ := h.describe hd.two
  obtain ⟨u,s,hu,hl,ho,hs⟩ := v.describe hd.two
  have he : 6*(x+y) ≤ 5*(x*y) := by nlinarith
  refine Or.inr ⟨.op 0 true t u,r+s+1,?_,?_,?_,Budget.bump hd (hr.mul hs) he⟩
  · simp [Trace.value,ht,hu]
  · simp only [Trace.mass];omega
  · simp only [Trace.nodes];omega

theorem Reduced.sum_one (h : Reduced b d x i) (hd : Safe b d)
    (hx : 2≤x) (hj : 1≤j) : Reduced b d (x+1) (i+j) := by
  have hb := hd.two
  obtain ⟨t,r,ht,hm,hn,hr⟩ := h.describe hb
  have he : 6*(x+1) ≤ 5*(x*b) := by nlinarith
  have hu : Budget b d (x*b) (i+j) r := by
    simpa only [pow_one,add_zero] using hr.mul ((Budget.base b d 1).weaken hb hj)
  refine Or.inr ⟨.op 0 true t (.atom 0 ⟨0,by omega⟩),r+1,?_,?_,?_,Budget.bump hd hu he⟩
  · simp [Trace.value,ht]
  · simp only [Trace.mass];omega
  · simp only [Trace.nodes];omega

theorem Reduced.sum (h : Reduced b d x i) (v : Reduced b d y j) (hd : Safe b d)
    (hy : 1≤y) (hj : 1≤j) (he : y≤x) : Reduced b d (x+y) (i+j) := by
  have hb := hd.two
  by_cases hx : x=1
  · rw [hx,show y=1 by omega]
    exact (Reduced.leaf hd (by decide : 1≤1+1) hb).weaken hb (by omega)
  by_cases hu : y=1
  · rw [hu];exact h.sum_one hd (by omega) hj
  by_cases hv : x=2
  · have hw : x+y=x*y := by rw [hv,show y=2 by omega]
    rw [hw];exact h.product v hb
  exact h.sum_many v hd (by omega) (by omega)

theorem reduction (e : Form b n c) (hd : Safe b d) : Reduced b d n c := by
  induction e with
  | leaf hx hu => exact Reduced.leaf hd hx hu
  | mul _ _ h v => exact h.product v hd.two
  | @add x y i j a f h v =>
    rcases le_total y x with he|he
    · exact h.sum v hd f.pos.1 f.pos.2 he
    rw [add_comm x,add_comm i]
    exact v.sum h hd a.pos.1 a.pos.2 he

theorem description (e : Form b n c) (hd : Safe b d) {m : ℕ} (hn : b^m ≤ n) :
    ∃ (t : Trace b) (r : ℕ), t.value=n ∧ t.mass≤c ∧ t.nodes ≤ 4*r+1 ∧ r+m*d ≤ c*d := by
  obtain ⟨t,r,ht,hm,hn',hr⟩ := (reduction e hd).describe hd.two
  exact ⟨t,r,ht,hm,hn',rank_bound hd.two hr hn⟩

end Campbell

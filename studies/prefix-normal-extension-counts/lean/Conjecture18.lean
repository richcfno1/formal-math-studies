import Rigidity

namespace Prefix
open Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

variable {w v x : Word} {i j m r : ℕ}

theorem Same.shift (g : Same w v) (h : Normal w) (k : Normal v)
    (s : Starts w) (u : Starts v) (l : w.length≤v.length) (m : ℕ) :
    wt w + Q w (v.length-w.length+m) = wt v + Q w m := by
  rw [← h.BQ,show w.length+(v.length-w.length+m)=v.length+m by omega,
    g.globalQ h k s u l m,← k.BQ]
  apply le_antisymm
  · apply B_le
    intro y hy fy
    refine Fits.le (x:=y) ?_ hy
    intro i t ht
    rw [g.rigid h k s u l ht]
    exact fy.all _ _
  apply B_le
  intro y hy fy
  exact (fy.weaken l (fun i hi => (g.prefix h k s u hi (by omega)).ge)).le hy

theorem Normal.hit (h : Normal w) (s : Starts w) (r : ℕ) :
    ∃ i, 0<i ∧ Q w (i-1)=r ∧ Q w i=r+1 := by
  have a := h.large s (r+1)
  let i := Nat.find a
  have b : r+1 ≤ Q w i := Nat.find_spec a
  have p : 0<i := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,h.Qzero] at b
    omega
  have c := Nat.find_min a (show i-1<i by omega)
  have d := h.Qsub (i-1) 1
  rw [show i-1+1=i by omega] at d
  have := B_len w 1
  exact ⟨i,p,by omega,by omega⟩

theorem Cross.transfer (h : Cross w x) (g : wt w < wt v)
    (l : v.length=w.length+1) : Cross v x := by
  intro i j hi
  have a := h (i+1) j (by omega)
  rw [show w.length+(i+1)+j=v.length+i+j by omega] at a
  have := S_lip x (show i≤i+1 by omega)
  omega

theorem Same.equal_length (g : Same w v) (h : Normal w) (k : Normal v)
    (s : Starts w) (u : Starts v) (l : w.length≤v.length) :
    w.length=v.length := by
  by_contra! neq
  obtain ⟨r,hr,rz,ro⟩ := h.hit s 0
  have e := g.shift h k s u l (r-1)
  rw [rz] at e
  have one := Q_mono w (show r≤v.length-w.length+(r-1) by omega)
  have bigger : wt w < wt v := by omega
  have short : w.length+r ≤ v.length := by
    have a := g.shift h k s u l 0
    rw [h.Qzero,Nat.add_zero] at a
    by_contra! t
    have b := Q_mono w (show v.length-w.length ≤ r-1 by omega)
    omega
  obtain ⟨M,_,_,hM⟩ := h.hit s (wt w)
  let m := max M (w.length+r+r)
  have mp : 0 < m := by unfold m; omega
  have low : w.length+r+r ≤ m := le_max_right _ _
  have mq : wt w+1 ≤ Q w m := hM.symm.trans_le (Q_mono _ (le_max_left _ _))
  have caseSplit : Q w m ≤ wt v ∨ v.length=w.length+1 := by
    by_cases d : m=M
    · left
      rw [d,hM]
      omega
    have hm : m=w.length+r+r := by unfold m at *; omega
    have b := B_sub w (w.length+(r-1)) (w.length+(r+1))
    rw [show (w.length+(r-1))+(w.length+(r+1))=w.length+m by omega,
      h.BQ,h.BQ,h.BQ] at b
    by_cases f : v.length=w.length+1
    · exact .inr f
    have := Q_mono w (show r+1 ≤ v.length-w.length+(r-1) by omega)
    omega
  have p : S v (w.length+r) = wt w+1 := by
    rw [g.rigid h k s u l short,h.BQ,ro]
  have witness : Normal (v ++ packed v m (w.length+r)) := by
    refine k.pack short (by omega) ?_
    rw [← g.globalQ h k s u l,p]
    exact mq
  have len := packed_len short (show w.length+r ≤ m by omega)
  have a : Normal (w ++ packed v m (w.length+r)) := by
    refine g.force mp ?_ len witness
    intro y yl yn
    refine k.criterion ?_ ?_ ?_
    · intro i _
      rw [← g.globalQ h k s u l]
      exact h.Qbound yn _
    · intro i t ht
      rw [g.rigid h k s u l ht]
      exact yn.tail.all _ _
    · rcases caseSplit with c|c
      · have b := h.weight yn
        rw [yl] at b
        exact cross_light (b.trans c)
      exact yn.cross.transfer bigger c
  let x := packed v m (w.length+r)
  have b := a.cross r (m-(w.length+r)) (by omega)
  rw [show w.length+r+(m-(w.length+r))=m by omega,S_sat len.le,packed_count,
    packed_blank,p] at b
  have f := S_mono x (show r≤m-(w.length+r) by omega)
  unfold x at f
  rw [packed_blank] at f
  omega

theorem Same.unique (g : Same w v) (h : Normal w) (k : Normal v)
    (s : Starts w) (u : Starts v) : w=v := by
  have l : w.length=v.length := by
    rcases le_total w.length v.length with e|e
    · exact g.equal_length h k s u e
    exact (g.symm.equal_length k h u s e).symm
  exact eq_word l (fun _ hi => g.prefix h k s u hi (by omega))

theorem conjecture18 (v w : List Bool) (sv : Starts v) (sw : Starts w)
    (hv : Normal v) (hw : Normal w) (hne : v≠w) :
    ∃ m : ℕ, 1≤m ∧ ext v m ≠ ext w m := by
  by_contra! h
  exact hne (Same.unique h hv hw sv sw)

end
end Prefix

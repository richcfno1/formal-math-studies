import Twin

open List
namespace MonoStack

def pass (p : Word) : ℕ → Word
  | 0 => p
  | j+1 => pass (t p) j

def Time (p : Word) (k : ℕ) : Prop :=
  Mono (pass p k) ∧ ∀ j < k, ¬ Mono (pass p j)

def Slow (p : Word) (k : ℕ) : Prop := Time p k ∧ Desc (pass p k)

@[simp] theorem pass_zero (p : Word) : pass p 0 = p := rfl
theorem pass_step (p : Word) (k : ℕ) : pass p (k+1) = pass (t p) k := rfl
theorem pass_succ (p : Word) (k : ℕ) : pass p (k+1) = t (pass p k) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (t p)

theorem pass_perm (p : Word) (k : ℕ) : pass p k ~ p := by
  induction k generalizing p with
  | zero => exact .refl _
  | succ k ih => exact (ih (t p)).trans (t_perm p)

@[simp] theorem pass_neg (p : Word) (k : ℕ) : pass (neg p) k = neg (pass p k) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [pass_step,pass_step,t_neg,ih]

@[simp] theorem time_neg {p : Word} {k : ℕ} : Time (neg p) k ↔ Time p k := by
  simp [Time]

theorem time_zero {p : Word} (h : Mono p) : Time p 0 :=
  ⟨h,by simp⟩

theorem time_step {p : Word} {k : ℕ} (h : ¬Mono p) (e : Time (t p) k) :
    Time p (k+1) := by
  refine ⟨e.1,?_⟩
  rintro (_|j) hj
  · exact h
  · exact e.2 j (by omega)

theorem time_unique {p : Word} {a b : ℕ} (ha : Time p a) (hb : Time p b) : a = b := by
  have ab : ¬ a < b := fun lt => hb.2 _ lt ha.1
  have ba : ¬ b < a := fun lt => ha.2 _ lt hb.1
  omega

theorem mono_split {p : Word} (l : 2 ≤ p.length) (a : Asc p) (d : Desc p) :
    False := by
  match p with
  | [] | [_] => simp at l
  | x::y::p =>
    exact not_lt_of_gt ((pairwise_cons.mp a).1 y (by simp))
      ((pairwise_cons.mp d).1 y (by simp))

theorem twin_order {x y : ℤ} {p q : Word} (ht : Twin x y p q) (hy : y < x)
    (l : 2 ≤ q.length) :
    (Asc p ↔ Asc q) ∧ (Desc p ↔ Desc q) := by
  have sub : q <+ p := by
    cases ht with
    | before u v _ _ => exact (Sublist.cons _ (.refl _)).append_left _
    | after u _ => exact (Sublist.cons_cons _ (Sublist.cons _ (.refl _))).append_left _
  have e := (twin_mono ht hy l).mpr
  constructor
  · refine ⟨fun h => h.sublist sub,fun h => ?_⟩
    exact (e (.inl h)).resolve_right fun d => mono_split l h (d.sublist sub)
  · refine ⟨fun h => h.sublist sub,fun h => ?_⟩
    exact (e (.inr h)).resolve_left fun a => mono_split l (a.sublist sub) h

def Equivalent (p q : Word) := ∀ k, (Asc (pass p k) ↔ Asc (pass q k)) ∧
    (Desc (pass p k) ↔ Desc (pass q k))

theorem twin_iter {x y : ℤ} {p q : Word} (ht : Twin x y p q) (hy : y < x)
    (l : 2 ≤ q.length) : Equivalent p q := by
  intro k
  induction k generalizing p q with
  | zero => exact twin_order ht hy l
  | succ k ih => exact ih (twin_step ht hy l) (by simpa)

@[simp] theorem equiv_neg {p q : Word} : Equivalent (neg p) (neg q) ↔ Equivalent p q := by
  simp only [Equivalent,pass_neg,asc_neg,desc_neg,and_comm]

theorem equiv_time {p q : Word} (e : Equivalent p q) (k : ℕ) : Time p k ↔ Time q k := by
  have hm (j : ℕ) : Mono (pass p j) ↔ Mono (pass q j) := or_congr (e j).1 (e j).2
  simp only [Time,hm]

theorem equiv_slow {p q : Word} (e : Equivalent p q) (k : ℕ) : Slow p k ↔ Slow q k :=
  and_congr (equiv_time e k) (e k).2

theorem slow_step {p : Word} {k : ℕ} (h : ¬Mono p) (e : Slow (t p) k) :
    Slow p (k+1) := ⟨time_step h e.1,e.2⟩

theorem slow_twin {p q : Word} {k : ℕ} (h : ¬Mono p) (ht : Equivalent (t p) q)
    (e : Slow q k) : Slow p (k+1) := slow_step h ((equiv_slow ht _).mpr e)

theorem maximal_split {p : Word} (h : p.Nodup) (n : p ≠ []) :
    ∃ u y v, p = u++y::v ∧ Large y (u++v) := by
  have ne : p.toFinset.Nonempty := by simpa
  obtain ⟨u,v,eq,_⟩ := eq_append_cons_of_mem
    (mem_toFinset.mp (p.toFinset.max'_mem ne))
  refine ⟨u,_,v,eq,?_⟩
  intro b hb
  have hm : b ∈ p := by rw [eq]; simp at hb ⊢; tauto
  have le := p.toFinset.le_max' b (mem_toFinset.mpr hm)
  have d := (perm_middle.nodup_iff.mp (eq ▸ h : (u++p.toFinset.max' ne::v).Nodup))
  have hn : b ≠ p.toFinset.max' ne := by
    intro e
    exact (nodup_cons.mp d).1 (e ▸ hb)
  exact lt_of_le_of_ne le hn

theorem tail_perm {a : ℤ} {p q : Word} (e : t (a::p) = q++[a]) : q ~ p := by
  have z := t_perm (a::p)
  rw [e] at z
  exact ((show a::q ~ q++[a] by symm; simp).trans z).cons_inv

theorem contract_max {a : ℤ} {p q : Word} (e : t (a::p) = q++[a])
    (ha : Large a p) (d : (a::p).Nodup) (l : 2 ≤ p.length) :
    (∃ y u, q = u++[y] ∧ Large y u) ∧ Equivalent (t (a::p)) q := by
  obtain ⟨u,y,v,rfl,h⟩ := maximal_split (nodup_cons.mp d).2 (by
    intro z; simp [z] at l)
  have ya := ha y (by simp)
  obtain ⟨w,hw⟩ := last_maximal (p:=u) (q:=v) d ya h
  rw [cons_append] at hw
  have eq : q = w++[y] :=
    append_cancel_right (e.symm.trans (hw.trans (by simp)))
  subst q
  have perm := tail_perm e
  have p' : w ~ u++v :=
    ((show y::w ~ w++[y] by symm; simp).trans (perm.trans perm_middle)).cons_inv
  have hw' : Large y w := fun b hb => h b (p'.mem_iff.mp hb)
  refine ⟨⟨y,w,rfl,hw'⟩,?_⟩
  rw [e,append_assoc]
  exact twin_iter (Twin.after _ hw') ya (by rw [perm.length_eq]; exact l)

theorem contract {a : ℤ} {p q : Word} (e : t (a::p) = q++[a])
    (ha : Endpt a p) (d : (a::p).Nodup) (l : 2 ≤ p.length) :
    Tail q ∧ Equivalent (t (a::p)) q := by
  rcases ha with small|large
  · have eq : t (-a::neg p) = neg q++[-a] := by
      rw [←neg_cons,t_neg,e]; simp
    obtain ⟨⟨y,u,h,h'⟩,e'⟩ := contract_max eq (large_neg.mpr small)
      (nodup_neg.mpr d) (by simpa)
    exact ⟨tail_neg.mp ⟨y,u,h,.inr h'⟩,equiv_neg.mp (by rw [← t_neg]; exact e')⟩
  · obtain ⟨⟨y,u,h,h'⟩,e'⟩ := contract_max e large d l
    exact ⟨⟨y,u,h,.inr h'⟩,e'⟩

end MonoStack

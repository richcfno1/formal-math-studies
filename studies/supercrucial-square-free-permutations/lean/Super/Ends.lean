import Super.Profile

namespace Super

def old (r a : Nat) := if a<r then a else a-1

def model (r c a : Nat) := if a=r then 2*c else 2*edge (old r a)+1

theorem first_bound {P : Nat → Prop} {n : Nat} (h : P n) :
    ∃ c, c ≤ n ∧ P c ∧ (0<c → ¬P (c-1)) := by
  induction n with
  | zero => exact ⟨0,by omega,h,by omega⟩
  | succ n ih =>
    by_cases e : P n
    · obtain ⟨c,a,b,d⟩ := ih e
      exact ⟨c,by omega,b,d⟩
    · exact ⟨n+1,by omega,h,fun _ => e⟩

variable {m r c : Nat} {w q : Seq}

theorem Profile.cut (h : Profile w m) (e : Extension w q (m+32) r) :
    ∃ c, c ≤ 16 ∧ ∀ i, i<16 → (q (shift r i)<q r ↔ edge i<c) := by
  let P := fun t => ∀ i, i<16 → q (shift r i)<q r → edge i<t
  obtain ⟨c,hc,g,d⟩ := first_bound (P:=P) (n:=16) (fun _ hi _ => edge_perm.2 _ hi)
  refine ⟨c,hc,?_⟩
  intro i hi
  refine ⟨g _ hi,?_⟩
  intro hu
  apply Classical.byContradiction
  intro hn
  apply d (by omega)
  intro j hj hj'
  have a := e.2 j i (by omega) (by omega)
  have b := h.initial i hi
  have k := h.initial j hj
  have f : q (shift r j)<q (shift r i) := by omega
  have lt : edge j < edge i := by
    simpa [cmp,b,k,f] using a
  omega

theorem Profile.end_pattern (h : Profile w m) (e : Extension w q (m+32) r)
    (hr : r≤2) : ∃ c, c≤16 ∧ Same q (model r c) 17 := by
  obtain ⟨c,hc,g⟩ := h.cut e
  have src (u : Nat) (hu : u<17) (ne : u≠r) :
      old r u < 16 ∧ shift r (old r u)=u :=
    by unfold old shift; repeat' first | split | omega
  have pos (u : Nat) (hu : u<17) (ne : u≠r) :
      q u<q r ↔ edge (old r u)<c := by
    obtain ⟨s,t⟩ := src u hu ne
    simpa [t] using g _ s
  refine ⟨c,hc,?_⟩
  intro i j hi hj
  apply Bool.eq_iff_iff.mpr
  rw [cmp,cmp,decide_eq_true_eq,decide_eq_true_eq]
  unfold model
  by_cases a : i=r
  · subst i
    by_cases b : j=r
    · subst j; simp
    · have f := pos j hj b
      have ne := mt (e.1 j r (by omega) (by omega)) b
      simp only [ite_true,ite_eq_right b]

      omega
  by_cases b : j=r
  · subst j
    have := pos i hi a
    simp only [ite_true,ite_eq_right a]
    omega
  obtain ⟨li,si⟩ := src i hi a
  obtain ⟨lj,sj⟩ := src j hj b
  have f := e.2 (old r i) (old r j) (by omega) (by omega)
  simp [cmp,h.initial _ li,h.initial _ lj,si,sj] at f

  simp only [ite_eq_right a,ite_eq_right b]
  omega

def squareB (w : Seq) (s p : Nat) : Bool :=
  (List.range p).all fun i => (List.range p).all fun j =>
    cmp w (s+i) (s+j) == cmp w (s+p+i) (s+p+j)

theorem squareB_iff {s p : Nat} : squareB w s p = true ↔ Sq w s p := by
  simp [squareB,List.all_eq_true,Sq]
  exact ⟨fun h i j a b => h i a j b, fun h i a j b => h i j a b⟩

def endTest (r c : Nat) : Bool :=
  ([(0,2),(1,2),(0,4),(0,8)] : List (Nat × Nat)).any fun sp =>
    2 ≤ sp.2 && sp.1+2*sp.2 ≤ 17 && squareB (model r c) sp.1 sp.2

theorem locked : ∀ r : Fin 3, ∀ c : Fin 17, endTest r.val c.val = true := by
  decide +kernel

theorem Profile.blocks (h : Profile w m) (e : Extension w q (m+32) r)
    (hr : r≤2) : ¬Free q (m+32+1) := by
  obtain ⟨c,hc,g⟩ := h.end_pattern e hr
  have a := locked ⟨r,by omega⟩ ⟨c,by omega⟩
  unfold endTest at a
  obtain ⟨⟨s,p⟩,_,z⟩ := List.any_eq_true.mp a
  simp only [Bool.and_eq_true,decide_eq_true_eq,squareB_iff] at z
  intro f
  have f' : Free q 17 := fun s p hp hl => f s p hp (by omega)
  exact g.free f' s p z.1.1 z.1.2 z.2

end Super

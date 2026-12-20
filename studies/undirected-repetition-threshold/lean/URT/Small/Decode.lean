import URT.Small.Flow

namespace URT.Small

variable {k i p r N : Nat} {t : Ternary} {s : States}

structure Signals (t : Ternary) (N : Nat) : Prop where
  legal : ∀ i, t i ≠ (true,true)
  after : ∀ i, (t i).2=true → (t (i+1)).2=false ∧ (t (i+2)).1=false
  mark : ∀ i, ∃ j, j+4 ≤ N ∧ t (i+j)=(false,false) ∧
    (t (i+j+1)).1=true ∧ (t (i+j+2)).2=true ∧ t (i+j+3)=(false,false)

theorem rank_unique : ∀ a b : Sym, a ≠ (true,true) → b ≠ (true,true) → rank a = rank b → a=b := by
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> decide

theorem third : ∀ a : Sym, a ≠ (true,true) → (rank a = 2 ↔ a.2=true) := by rintro ⟨_|_,_|_⟩ <;> decide

theorem second : ∀ a : Sym, rank a = 1 ↔ a.1=true := by rintro ⟨_|_,_|_⟩ <;> decide

namespace Tracks

theorem near (h : Tracks k t s) (v : Signals t N) (i : Nat) :
    read s i = read s (i+(k-2)) ↔ (t i).2=true := by
  rw [h.out,← third _ (v.legal i)]
  have := rank_le (t i)
  have := h.size
  exact ⟨fun a => (h.bij i).inj _ _ (by omega) (by omega) a.symm,
    fun e => by rw [e]; rfl⟩

theorem right (h : Tracks k t s) (v : Signals t N) (i : Nat) (a : (t i).2=false) :
    s (i+1) 1=read s i := by
  have := h.size
  have := rank_le (t i)
  have b : rank (t i)≠2 := fun e => by have := (third _ (v.legal i)).mp e; simp [a] at this
  rw [h.step _ _ (by omega),tau,ite_eq_right (by omega),ite_eq_left (by omega)]
  rfl

theorem next (h : Tracks k t s) (v : Signals t N) (i : Nat) (a : (t i).2=false) :
    read s i = read s (i+(k-1)) ↔ (t (i+1)).1=true := by
  have := rank_le (t (i+1))
  have := h.size
  rw [show i+(k-1)=i+1+(k-2) by omega,h.out,← h.right v _ a,← second]
  exact ⟨fun e => (h.bij _).inj _ _ (by omega) (by omega) e.symm,fun e => by rw [e]⟩

theorem equalIf (h : Tracks k t s) (v : Signals t N) (hm : Fwd (read s) i p r)
    (a : (t i).2=false) (m : k ≤ r+1) : Same k s (i+1) p := by
  have := h.size
  have b : (t (i+p)).2=false := by
    cases q : (t (i+p)).2
    · rfl
    have t := (h.near v _).mpr q
    rw [← hm (k-2) (by omega),← show read s i=read s (i+p) from hm 0 (by omega),
      h.near v i,a] at t
    contradiction
  have matchRest (x : Nat) (j : 1 ≤ x) (hx : x < k) : s (i+1) x=s (i+p+1) x := by
    by_cases l : x=1
    · subst x
      rw [h.right v _ a,h.right v _ b]
      exact hm 0 (by omega)
    have u := hm (1+(x-2)) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc,h.slot _ _ (by omega),h.slot _ _ (by omega),
      show 2+(x-2)=x by omega] at u
    exact u
  intro x hx
  rw [show i+1+p=i+p+1 by omega]
  by_cases j : 1 ≤ x
  · exact matchRest x j hx
  obtain ⟨y,hy,e⟩ := (h.bij (i+p+1)).onto _ ((h.bij (i+1)).bound x hx)
  by_cases f : 1 ≤ y
  · have := (h.bij (i+1)).inj y x hy hx ((matchRest y f hy).trans e)
    omega
  rw [show y=x by omega] at e
  exact e.symm

theorem forward (h : Tracks k t s) (v : Signals t N) (hm : Fwd (read s) i p r)
    (e : Same k s i p) {n : Nat} (m : n+(k-2) ≤ r) : Fwd t i p n := by
  intro j u
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have f : Fwd t i p j := fun z a => ih z a (by omega)
    have g := h.follow e f j (Nat.le_refl _)
    have a := hm (j+(k-2)) (by omega)
    have := h.size
    have := rank_le (t (i+j))
    have := rank_le (t (i+p+j))
    rw [← Nat.add_assoc,← Nat.add_assoc,h.out,h.out,g _ (by omega),show i+j+p=i+p+j by omega] at a
    exact rank_unique _ _ (v.legal _) (v.legal _) ((h.bij _).inj _ _ (by omega) (by omega) a)

theorem decode (h : Tracks k t s) (v : Signals t N)
    (hm : Fwd (read s) i p r) (m : k ≤ r) :
    ∃ a, Same k s a p ∧ Fwd t a p (r-k) := by
  have hk := h.size
  by_cases e : (t i).2=false
  · have b := h.equalIf v hm e (by omega)
    refine ⟨i+1,b,h.forward v (r:=r-1) ?_ b (by omega)⟩
    intro j a
    rw [Nat.add_assoc,show i+1+p+j=i+p+(1+j) by omega]
    exact hm _ (by omega)
  have g : Fwd (read s) (i+1) p (r-1) := by
    intro j a
    rw [Nat.add_assoc,show i+1+p+j=i+p+(1+j) by omega]
    exact hm _ (by omega)
  have b := h.equalIf v g (v.after i (by cases f : (t i).2 <;> simp_all)).1 (by omega)
  refine ⟨i+2,b,h.forward v (r:=r-2) ?_ b (by omega)⟩
  intro j a
  rw [show i+1+1+j=i+(2+j) by omega,show i+2+p+j=i+p+(2+j) by omega]
  exact hm (2+j) (by omega)

/-- The reversed image of the marker would force the forbidden code 3?2. -/
theorem reverse (h : Tracks k t s) (v : Signals t N)
    (hm : Rev (read s) i p r) : r < k + N := by
  have hk := h.size
  obtain ⟨j,l,a,b,c,_⟩ := v.mark i
  by_cases m : r < k+N
  · exact m
  let x := i+p+(r-(j+k+2))
  have flip (z : Nat) (d : z ≤ k+1) :
      read s (i+j+z)=read s (x+(k+1-z)) := by
    rw [Nat.add_assoc,hm _ (by omega)]
    exact congrArg (read s) (by unfold x; omega)
  have f := (h.near v _).mpr c
  rw [show i+j+2+(k-2)=i+j+k by omega,flip 2 (by omega),flip k (by omega),
    show k+1-2=k-1 by omega,show k+1-k=1 by omega,
    show x+(k-1)=x+1+(k-2) by omega] at f
  have m3 := (h.near v _).mp f.symm
  obtain ⟨h1,h2⟩ := v.after _ m3
  have st := (h.next v (i+j) (by rw [a])).mpr b
  have st' := st.trans (flip (k-1) (by omega))
  rw [show k+1-(k-1)=2 by omega,show read s (i+j)=read s (x+(k+1)) by
    simpa using flip 0 (by omega),show x+(k+1)=x+2+(k-1) by omega] at st'
  have z := (h.next v (x+2) h1).mp st'.symm
  exact (Bool.false_ne_true (h2.symm.trans z)).elim

end Tracks

end URT.Small

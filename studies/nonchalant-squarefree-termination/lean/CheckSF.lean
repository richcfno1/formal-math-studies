import Syn
namespace Nonchalant
open List
variable {α : Type}

/-- There is a common prefix of length d. -/
def Match (d : Nat) (x y : List α) := d≤x.length ∧ d≤y.length ∧ x.take d=y.take d

def Later (d : Nat) (x y : List α) := ∃ i, Match d (x.drop i) (y.drop i)

theorem Match.cut {d r : Nat} {x y : List α} (h : Match d x y) (l : r≤d) :
    Match r x y := by
  obtain ⟨u,v,e⟩ := h
  have t := congrArg (take r) e
  exact ⟨by omega,by omega,by simpa [take_take,Nat.min_eq_left l,Nat.min_eq_right l] using t⟩

theorem later_cons {d : Nat} {a b : α} {x y : List α} :
    Later d (a::x) (b::y) ↔ Match d (a::x) (b::y) ∨ Later d x y := by
  constructor
  · rintro ⟨_|i,h⟩
    · left;simpa using h
    · exact .inr ⟨i,by simpa using h⟩
  · rintro (h|⟨i,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨i+1,by simpa using h⟩

def Hit (d r : Nat) (x y : List α) := Match r x y ∨ Later d x y

theorem hit_cons {d r : Nat} {a b : α} {x y : List α} (l : r≤d) :
    Hit (d+1) (r+1) (a::x) (b::y) ↔ (a=b ∧ Match r x y) ∨ Later (d+1) x y := by
  have f : Match (r+1) (a::x) (b::y) ↔ a=b ∧ Match r x y := by
    simp only [Match,length_cons,Nat.succ_le_succ_iff,take_succ_cons,cons.injEq]
    constructor <;> rintro ⟨g,h,i,j⟩ <;> first | exact ⟨i,g,h,j⟩ | exact ⟨h,i,g,j⟩
  rw [Hit,later_cons,f]
  constructor
  · rintro (h|h|h)
    · exact .inl h
    · exact .inl (f.mp (h.cut (by omega)))
    · exact .inr h
  · rintro (h|h)
    · exact .inl h
    · exact .inr (.inr h)

theorem hit_full (d : Nat) (x y : List α) : Hit d d x y ↔ Later d x y := by
  constructor
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact h
  · exact Or.inr

/-- Linear scan for d+1 consecutive equal pairs. r+1 more are needed. -/
def scan [BEq α] (d r : Nat) : List α → List α → Bool
  | [],_ => false
  | _,[] => false
  | a::x,b::y =>
    if a==b then match r with
      | 0 => true
      | r+1 => scan d r x y
    else scan d d x y

theorem scan_spec [BEq α] [LawfulBEq α] (x y : List α) {d r : Nat} (l : r≤d) :
    scan d r x y = true ↔ Hit (d+1) (r+1) x y := by
  induction x generalizing r y with
  | nil => simp [scan,Hit,Later,Match]
  | cons a x ih =>
    cases y with
    | nil => simp [scan,Hit,Later,Match]
    | cons b y =>
      rw [scan.eq_def,hit_cons l]
      by_cases e : a=b
      · cases r with
        | zero => simp [e,Match]
        | succ r => simp [e,ih y (r:=r) (by omega),Hit]
      · simp [e,ih y (Nat.le_refl d),hit_full]

def freeB [BEq α] (w : List α) : Bool :=
  (range (w.length/2)).all fun d => !(scan d d w (w.drop (d+1)))

theorem later_square {w : List α} {d : Nat} (h : Later d w (w.drop d)) :
    ∃ z, z.length=d ∧ z++z <:+: w := by
  obtain ⟨i,h⟩ := h
  rw [drop_drop,Nat.add_comm d i,←drop_drop] at h
  obtain ⟨p,_,e⟩ := h
  let u := w.drop i
  refine ⟨u.take d,by rw [length_take,Nat.min_eq_left p],w.take i,(u.drop d).drop d,?_⟩
  change u.take d=(u.drop d).take d at e
  have t := take_append_drop d (u.drop d)
  rw [←e] at t
  rw [append_assoc,append_assoc,t,take_append_drop]
  exact take_append_drop i w

theorem square_later {w z : List α} (h : z++z <:+: w) : Later z.length w (w.drop z.length) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a.length,?_⟩
  rw [drop_drop,Nat.add_comm z.length,←drop_drop,append_assoc,drop_left,append_assoc,drop_left]
  simp [Match]

theorem free_spec [BEq α] [LawfulBEq α] (w : List α) : freeB w = true ↔ SF w := by
  simp only [freeB,all_eq_true,mem_range,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro h z nz g
    have l := g.sublist.length_le
    rw [length_append] at l
    have p := square_later g
    have t : 0<z.length := by cases z <;> simp_all
    cases q : z.length with
    | zero => omega
    | succ d =>
      rw [q] at p
      have u := (scan_spec w (w.drop (d+1)) (Nat.le_refl d)).mpr ((hit_full _ _ _).mpr p)
      exact h d (by omega) u
  · intro f d _ u
    have g := (hit_full _ _ _).mp ((scan_spec w (w.drop (d+1)) (Nat.le_refl d)).mp u)
    obtain ⟨z,l,t⟩ := later_square g
    exact f z (by intro e;rw [e,length_nil] at l;omega) t
end Nonchalant

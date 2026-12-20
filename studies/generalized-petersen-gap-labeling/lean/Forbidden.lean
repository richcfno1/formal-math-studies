import Words

namespace GP

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

def c0 (r : Row) := gap r.f r.e r.a
def c1 (r : Row) := gap r.d r.f r.b
def c2 (r : Row) := gap r.e r.d r.c

def good (r : Row) : Bool := decide (c0 r ≠ c1 r ∧ c1 r ≠ c2 r ∧ c2 r ≠ c0 r)

def selected : List Row :=
  (((List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
    (List.range 3).flatMap fun c => (List.range 3).flatMap fun d =>
    (List.range 3).flatMap fun e => (List.range 3).map fun f => (⟨a,b,c,d,e,f⟩ : Row))).filter good

theorem selectedMem (r : Row) (a : r.a < 3) (b : r.b < 3) (c : r.c < 3) (d : r.d < 3)
    (e : r.e < 3) (f : r.f < 3) (h : c0 r ≠ c1 r ∧ c1 r ≠ c2 r ∧ c2 r ≠ c0 r) : r ∈ selected := by
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true h⟩
  simp only [List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨_,a,_,b,_,c,_,d,_,e,_,f,rfl⟩

def passesThree (r : Row) := decide (
  gap r.c r.b r.d ≠ gap r.a r.c r.e ∧ gap r.a r.c r.e ≠ gap r.b r.a r.f ∧
  gap r.b r.a r.f ≠ gap r.c r.b r.d ∧ gap r.c r.b r.d ≠ c0 r ∧
  gap r.a r.c r.e ≠ c1 r ∧ gap r.b r.a r.f ≠ c2 r)

def passesSix (r s : Row) :=
  let A := gap s.c s.a r.d
  let B := gap r.a r.b s.d
  let C := gap s.a s.b r.e
  let D := gap r.b r.c s.e
  let E := gap s.b s.c r.f
  let F := gap r.c r.a s.f
  decide (A ≠ B ∧ B ≠ C ∧ C ≠ D ∧ D ≠ E ∧ E ≠ F ∧ F ≠ A ∧
    A ≠ c0 r ∧ B ≠ c0 s ∧ C ≠ c1 r ∧ D ≠ c1 s ∧ E ≠ c2 r ∧ F ≠ c2 s)

set_option maxRecDepth 4000 in
theorem noThree : (selected.all fun r => !(passesThree r))=true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem noSix : (selected.all fun r => selected.all fun s => !(passesSix r s))=true := by
  decide +kernel

theorem forbidThree : ¬ Realizes 3 1 3 := by
  rintro ⟨x,y,p,t,b,h⟩
  let r : Row := ⟨x 0,x 1,x 2,y 0,y 1,y 2⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [Local,outer,inner] at h0 h1 h2
  have P (f : Word) (s : Cyclic 3 f) : f (-1)=f 2 ∧ f 3=f 0 ∧ f 4=f 1 :=
    ⟨(s (-1)).symm,s 0,s 1⟩
  simp only [(P x p).1,(P x p).2.1,(P x p).2.2,(P y t).1,(P y t).2.1,(P y t).2.2] at h0 h1 h2
  have w : r ∈ selected := selectedMem r (b 0).1 (b 1).1 (b 2).1 (b 0).2 (b 1).2 (b 2).2
    ⟨h0.2.1,h1.2.1,h2.2.1⟩
  have g : passesThree r=true := decide_eq_true ⟨h0.1,h1.1,h2.1,h0.2.2,h1.2.2,h2.2.2⟩
  have c := List.all_eq_true.mp noThree r w
  simp [g] at c

theorem forbidSix : ¬ Realizes 6 2 3 := by
  rintro ⟨x,y,p,t,b,h⟩
  let r : Row := ⟨x 0,x 2,x 4,y 0,y 2,y 4⟩
  let s : Row := ⟨x 1,x 3,x 5,y 1,y 3,y 5⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [Local,outer,inner] at h0 h1 h2 h3 h4 h5
  have P (f : Word) (z : Cyclic 6 f) :
      f (-2)=f 4 ∧ f (-1)=f 5 ∧ f 6=f 0 ∧ f 7=f 1 ∧ f 8=f 2 ∧ f 9=f 3 :=
    ⟨(z (-2)).symm,(z (-1)).symm,z 0,z 1,z 2,z 3⟩
  obtain ⟨_,X5,X0,X1,_,_⟩ := P x p
  obtain ⟨Y4,Y5,Y0,Y1,Y2,Y3⟩ := P y t
  simp only [X5,X0,X1,Y4,Y5,Y0,Y1,Y2,Y3] at h0 h1 h2 h3 h4 h5
  have u : r ∈ selected := selectedMem r (b 0).1 (b 2).1 (b 4).1 (b 0).2 (b 2).2 (b 4).2
    ⟨h0.2.1,h2.2.1,h4.2.1⟩
  have v : s ∈ selected := selectedMem s (b 1).1 (b 3).1 (b 5).1 (b 1).2 (b 3).2 (b 5).2
    ⟨h1.2.1,h3.2.1,h5.2.1⟩
  have g : passesSix r s=true := decide_eq_true ⟨h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,
    h0.2.2,h1.2.2,h2.2.2,h3.2.2,h4.2.2,h5.2.2⟩
  have c := List.all_eq_true.mp (List.all_eq_true.mp noSix r u) s v
  simp [g] at c

end GP

import Petersen

namespace GP

def Mode (n a b : ℤ) :=
 (2*n ≤ 5*a ∧ 5*a ≤ 3*n ∧ 2*n ≤ 5*b ∧ 5*b ≤ 3*n) ∨
 (4*n ≤ 9*a ∧ 9*a ≤ 5*n ∧ n ≤ 3*b ∧ 3*b ≤ 2*n) ∨
 (4*n ≤ 9*b ∧ 9*b ≤ 5*n ∧ n ≤ 3*a ∧ 3*a ≤ 2*n)

def Found (n k : ℤ) := ∃ a b d, a*k=b+n*d ∧ Mode n a b

def profile (n u v : ℤ) : Word := fun i =>
  if (i%n)*u < n then 2 else if (i%n)*u < v*n then 1 else 0

def peak (f : Word) (a z : ℤ) := max (f (z-a)) (f (z+a))

def Works (n a b : ℤ) (f : Word) :=
  Cyclic n f ∧ (∀ i, f i < 3) ∧ ∀ z,
    f z ≠ f (z+b) ∧ peak f a z ≠ f z ∧ peak f a z ≠ peak f a (z+a)

variable {n a b k d : ℤ} {f : Word}

theorem norm (_hn : 0 < n) {z : ℤ} (l : -n ≤ z) (r : z < 3*n) :
    z%n=if z < 0 then z+n else if z < n then z else if z < 2*n then z-n else z-n-n := by
  split
  · rw [←Int.emod_eq_of_lt (b:=n) (a:=z+n) (by omega) (by omega),Int.add_emod_right]
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  split
  · rw [←Int.emod_eq_of_lt (b:=n) (a:=z-n) (by omega) (by omega),Int.sub_emod_right]
  · rw [←Int.emod_eq_of_lt (b:=n) (a:=z-n-n) (by omega) (by omega),Int.sub_emod_right,Int.sub_emod_right]

set_option maxHeartbeats 800000 in
theorem template (hn : 0 < n) {u v : ℤ}
    (h : (2*n ≤ 5*a ∧ 5*a ≤ 3*n ∧ 2*n ≤ 5*b ∧ 5*b ≤ 3*n ∧ u=5 ∧ v=3) ∨
        (4*n ≤ 9*a ∧ 9*a ≤ 5*n ∧ n ≤ 3*b ∧ 3*b ≤ 2*n ∧ u=3 ∧ v=2)) :
    Works n a b (profile n u v) := by
  have p : Cyclic n (profile n u v) := by intro i; simp [profile]
  refine ⟨p,fun i => by unfold profile; split_ifs <;> decide,?_⟩
  intro i
  have piv (j : ℤ) : profile n u v (i+j)=profile n u v (i%n+j) := by
    simp only [profile,Int.emod_add_emod]
  unfold peak
  rw [add_sub_cancel_right,add_assoc,sub_eq_add_neg,piv,piv,piv,piv,reduced p i]
  generalize hz : i%n=z
  have L : 0 ≤ z := hz ▸ Int.emod_nonneg _ (by omega)
  have R : z < n := hz ▸ Int.emod_lt_of_pos _ hn
  unfold profile
  rw [Int.emod_eq_of_lt L R,norm hn (z:=z+b) (by omega) (by omega),
    norm hn (z:=z+ -a) (by omega) (by omega),norm hn (z:=z+a) (by omega) (by omega),
    norm hn (z:=z+(a+a)) (by omega) (by omega)]
  rcases h with ⟨_,_,_,_,rfl,rfl⟩|⟨_,_,_,_,rfl,rfl⟩ <;> grind

theorem routed (p : Cyclic n f) (h : a*k=b+n*d) (i j : ℤ) :
    f (a*(i+k)+j)=f (a*i+b+j) := by
  rw [mul_add,h,show a*i+(b+n*d)+j=a*i+b+j+n*d by ring,shiftMul p]

theorem routeBack (p : Cyclic n f) (h : a*k=b+n*d) (i : ℤ) :
    f (a*(i-k))=f (a*i-b) := by
  rw [mul_sub,h,show a*i-(b+n*d)=a*i-b+n*(-d) by ring,shiftMul p]

theorem gapZero (x y : ℕ) : gap x y 0=max x y := by simp [gap]

theorem onOuter (h : a*k=b+n*d) (w : Works n a b f) : Realizes n k 3 := by
  obtain ⟨p,c,e⟩ := w
  let x : Word := fun i => f (a*i)
  let y : Word := fun _ => 0
  have A (i : ℤ) : outer x y i=peak f a (a*i) := by
    simp [outer,x,y,peak,mul_sub,mul_add,gapZero]
  have B (i : ℤ) : inner k x y i=f (a*i) := by simp [inner,x,y,gap]
  refine ⟨x,y,fun i => by dsimp [x]; rw [mul_add,mul_comm a n,shiftMul p],fun _ => rfl,
    fun i => ⟨c _,by decide⟩,?_⟩
  intro i
  have r := routed p h i 0
  simp only [add_zero] at r
  unfold Local
  rw [A,A,B,B,r,mul_add,mul_one]
  exact ⟨(e _).2.2,(e _).1,(e _).2.1⟩

theorem onInner (h : a*k=b+n*d) (w : Works n b a f) : Realizes n k 3 := by
  obtain ⟨p,c,e⟩ := w
  let y : Word := fun i => f (a*i)
  let x : Word := fun _ => 0
  have A (i : ℤ) : outer x y i=f (a*i) := by simp [outer,x,y,gap]
  have B (i : ℤ) : inner k x y i=peak f b (a*i) := by
    have r := routed p h i 0
    simp only [add_zero] at r
    dsimp [inner,x,y,peak]
    rw [r,routeBack p h,gapZero]
  refine ⟨x,y,fun _ => rfl,fun i => by dsimp [y]; rw [mul_add,mul_comm a n,shiftMul p],
    fun i => ⟨by decide,c _⟩,?_⟩
  intro i
  have r : peak f b (a*(i+k))=peak f b (a*i+b) := by
    unfold peak
    rw [sub_eq_add_neg,routed p h,routed p h i b,sub_eq_add_neg]
  unfold Local
  rw [A,A,B,B,r,mul_add,mul_one]
  exact ⟨(e _).1,(e _).2.2,Ne.symm (e _).2.1⟩

theorem phase (hn : 0 < n) (h : Found n k) : Realizes n k 3 := by
  obtain ⟨a,b,d,e,f⟩ := h
  rcases f with f|f|f
  · apply onOuter e (f:=profile n 5 3)
    exact template hn (Or.inl (by omega))
  · apply onOuter e (f:=profile n 3 2)
    exact template hn (Or.inr (by omega))
  · apply onInner e (f:=profile n 3 2)
    exact template hn (Or.inr (by omega))

end GP

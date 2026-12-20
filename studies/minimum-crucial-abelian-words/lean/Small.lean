import Interior
namespace Minimum.Sheet
variable {R : Type} [DecidableEq R] (S : Sheet R) {i j : R}

def Minor (i : R) := ¬S.Flat i ∧ S.y i<S.B

theorem different (h : Many R) (i : R) : ∃ q, i≠q ∧ S.y q<S.B := by
  obtain ⟨j,l,ij,il,jl⟩ := h i
  have b := S.high j
  have c := S.high l
  have a := S.unique_y h jl
  by_cases g : S.y j<S.B
  · exact ⟨j,ij,g⟩
  · exact ⟨l,il,by omega⟩

theorem own (h : Many R) (m : S.Minor i) :
    S.B*S.M i i=S.b i*S.y i+1 := by
  have a := (S.bounds (S.bp h i) i).2
  simp [tick] at a
  have b := S.diagonal i
  by_contra hn
  have e : S.B*S.M i i=S.b i*S.y i := by omega
  apply m.1
  intro j
  by_cases ne : i=j
  · subst j; exact e
  rcases S.endpoint h ne with g|g
  · exact g
  · exact (S.separate h i m.2 (S.yp i) e (S.yk j) (S.yp j) g).elim

theorem smaller (h : Many R) (m : S.Minor i) :
    ∃ a, S.y i+a=S.B ∧ a*S.b i=S.k ∧ 2*a≤S.k ∧ S.M i i+1=S.b i := by
  have g := S.gap
  obtain ⟨q,iq,lq⟩ := S.different h i
  have eq := S.nonflat_lower h m.1 lq iq
  have p := S.offpos (S.bp h i) iq
  have bp : 2 ≤ S.b i := by
    by_contra hn
    have f := S.bp h i
    rw [show S.b i=1 by omega,Nat.one_mul] at eq
    have := Nat.mul_le_mul_left S.k p
    omega
  let a := S.B-S.y i
  have y := m.2
  have f := S.own h m
  have u := Nat.mul_le_mul_left (S.b i) (show S.y i+1≤S.B from y)
  have v : S.M i i < S.b i := by
    by_contra hn
    have := Nat.mul_le_mul_left S.B (show S.b i≤S.M i i by omega)
    linarith
  have ea : a*S.b i=(S.b i-S.M i i)*S.B+1 := by
    unfold a
    rw [Nat.sub_mul,Nat.sub_mul]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (S.b i) S.B] at u
    rw [Nat.mul_comm (S.y i),Nat.mul_comm (S.b i) S.B,Nat.mul_comm (S.M i i)]
    omega
  have ew : S.M i i+1=S.b i := by
    by_contra hn
    refine S.no_interior h i a (S.b i-S.M i i) (by unfold a; omega) (by omega) ?_
    rw [g,Nat.mul_add,Nat.mul_one]
    omega
  rw [show S.b i-S.M i i=1 by omega,Nat.one_mul,←g] at ea
  exact ⟨a,by unfold a; omega,ea,by rw [←ea,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ bp,ew⟩

theorem entry (h : Many R) (m : S.Minor i) (ne : i≠j) (y : S.y j<S.B)
    {a : ℕ} (eq : a*S.b i=S.k) : a*S.M i j=S.y j := by
  have e := S.nonflat_lower h m.1 y ne
  rw [←eq,Nat.mul_comm a,Nat.mul_assoc] at e
  exact Nat.mul_left_cancel (S.bp h i) e

theorem minor_unique (h : Many R) (m : S.Minor i) (n : S.Minor j) : i=j := by
  by_contra ne
  obtain ⟨a,ya,ea,la,xa⟩ := S.smaller h m
  obtain ⟨b,yb,eb,lb,xb⟩ := S.smaller h n
  have g := S.gap
  have z := S.entry h m ne n.2 ea
  have w := S.entry h n (Ne.symm ne) m.2 eb
  rw [←xa] at ea
  rw [←xb] at eb
  have p := m.2
  have q := n.2
  have r := S.cross i j (2*a) (2*b) ne (by omega) la (by omega) lb (by linarith)
  linarith

theorem three_sum (h : Many R) {l : R} (ij : i≠j) (il : i≠l) (jl : j≠l)
    (m : S.Minor i) (n : S.y j=S.B ∧ ¬S.Flat j) : 2*S.k≤S.y i+S.y j+S.y l+1 := by
  have h₁ := S.unique_y h jl
  have h₂ := S.high l
  have hl : S.y l<S.B := by omega
  obtain ⟨a,ya,ea,_,_⟩ := S.smaller h m
  have z := S.entry h m il hl ea
  have al := Nat.le_of_dvd (S.yp l) (show a ∣ S.y l from ⟨_,z.symm⟩)
  have g := S.gap
  suffices a≠S.y l by omega
  intro e
  have u := S.nonflat_lower h n.2 m.2 ij.symm
  have v := S.nonflat_lower h n.2 hl jl
  have w : S.k*(S.M j i+S.M j l) + S.b j = S.k*S.b j := by
    have f : S.y i + S.y l + 1 = S.k := by omega
    have m' := congrArg (S.b j * ·) f
    linarith only [u,v,m']
  have d : S.k ∣ S.b j := (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr
    (w.symm ▸ Nat.dvd_mul_right _ _)
  have := Nat.le_of_dvd (S.bp h j) d
  have := S.limit j
  omega
end Minimum.Sheet

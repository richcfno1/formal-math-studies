import Limit

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


theorem tiny_cover (ha : 0<a) (hb : a≤1) (h : coin a n≤x) : InTail a n x := by
  rcases h.eq_or_lt with rfl|h
  · exact ⟨n,le_rfl,rfl⟩
  obtain ⟨r,⟨i,rfl⟩,hl,hu⟩ := residue ha x
  have hg : (coin a n:ℝ)+1≤x := by exact_mod_cast h
  have hn : (n:ℤ)≤ i := by
    have : (n:ℝ)≤ i := by nlinarith [(coin_bounds a n).2]
    exact_mod_cast this
  refine ⟨i.toNat,by omega,Eq.symm (Int.floor_eq_iff.mpr ?_)⟩
  have he : (i.toNat:ℝ)=(i:ℝ) := by exact_mod_cast (show (i.toNat:ℤ)=i by omega)
  rw [he]
  constructor <;> linarith

theorem tiny_gap (ha : 0<a) (hb : a≤1) (n : ℕ) :
    IsGreatest (Gap a n) (G a n) ∧
    (G a n= -1 ∧ coin a n≤1 ∨ G a n=coin a n-1 ∧ 1<coin a n) := by
  have hc : 0≤coin a n := Int.floor_nonneg.mpr (by positivity)
  have cover (x : ℤ) (h : coin a n≤x) : Can a n x :=
    ⟨[x],by simp [tiny_cover ha hb h],by simp⟩
  have below (x : ℤ) (h : Can a n x) : x=0 ∨ coin a n≤x := by
    obtain ⟨l,h,rfl⟩ := h
    have hh : (l.length:ℤ)*coin a n≤l.sum := by
      induction l with
      | nil => simp
      | cons y l ih =>
        rw [List.forall_mem_cons] at h
        obtain ⟨i,hi,rfl⟩ := h.1
        have hm : coin a n≤coin a i :=
          Int.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ha.le)
        rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith [ih h.2]
    by_cases he : l=[]
    · simp [he]
    have : (1:ℤ)≤l.length := by exact_mod_cast (List.length_pos_iff.mpr he)
    right
    nlinarith
  have hg : IsGreatest (Gap a n) (G a n) :=
    max_gap ⟨-1,fun h => by have := below _ h;omega⟩ ⟨_,cover⟩
  have ht : G a n<coin a n := lt_of_not_ge (fun h => hg.1 (cover _ h))
  refine ⟨hg,?_⟩
  by_cases h : coin a n≤1
  · have h1 : -1≤G a n := hg.2 (show (-1:ℤ)∈Gap a n from fun h => by have := below _ h;omega)
    have h2 : G a n≠0 := fun he => hg.1 ⟨[],by simp,by simp [he]⟩
    exact Or.inl ⟨by omega,h⟩
  have hh : coin a n-1≤G a n :=
    hg.2 (show coin a n-1∈Gap a n from fun h => by have := below _ h;omega)
  exact Or.inr ⟨by omega,by omega⟩

theorem tiny_limit (ha : 0<a) (hb : a≤1) : Slope (G a) a := by
  have hl : Sublinear (fun _ => 0) := by simp [Sublinear,Slope]
  have h : Slope (G a) ((1:ℕ)*a) := by
    apply slope_of_bound (C:=2) hl
    intro n
    have := (tiny_gap ha hb n).2
    have hc : 0≤coin a n := Int.floor_nonneg.mpr (by positivity)
    simp only [Nat.cast_one,one_mul,mul_zero,add_zero]
    constructor <;> omega
  simpa using h

theorem integer_divides {m : ℕ} (h : Can m n x) : (m:ℤ)∣x := by
  obtain ⟨l,hl,rfl⟩ := h
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨i,_,rfl⟩ := hl.1
    rw [List.sum_cons]
    apply dvd_add _ (ih hl.2)
    have he : coin m i=(i:ℤ)*m := by
      unfold coin
      exact Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)
    rw [he];exact dvd_mul_left _ _

theorem integer_unbounded {m : ℕ} (hm : 1<m) (n : ℕ) : ¬BddAbove (Gap m n) := by
  rintro ⟨b,hb⟩
  let x := (m:ℤ)*|b|+1
  have hg : x∈Gap m n := by
    intro h
    have : (m:ℤ)∣1 := (dvd_add_right (dvd_mul_right (m:ℤ) |b|)).mp (integer_divides h)
    have hm' : 1<(m:ℤ) := by exact_mod_cast hm
    have := Int.le_of_dvd (show 0<(1:ℤ) by decide) this
    omega
  have : x≤b := hb hg
  have hm' : 1<(m:ℤ) := by exact_mod_cast hm
  unfold x at this
  nlinarith [abs_nonneg b,le_abs_self b]

end Beatty

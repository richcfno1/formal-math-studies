import Break

noncomputable section
namespace ConeCount
open Finset

variable {p : ℕ → ℕ} {n : ℕ}

theorem exists_corner (u : Concave p) (h : p n = 0) (g : 0 < p 0) :
    ∃ e : Edge, e.1 ≤ n ∧ Corner p e := by
  have a : 0 < n := by by_contra! t; have : n = 0 := Nat.eq_zero_of_le_zero t; subst n; omega
  let R (i : ℕ) := ((p 0 - p i : ℕ) : ℚ) / i
  let A := Icc 1 n
  have na : n ∈ A := mem_Icc.mpr ⟨a,le_rfl⟩
  obtain ⟨b,hb,u'⟩ := exists_max_image A R ⟨n,na⟩
  let U := A.filter (fun i => R i = R b)
  have v : U.Nonempty := ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  let t := U.max' v
  have j := mem_filter.mp (show t ∈ U from max'_mem _ v)
  have t1 : 0 < t := (mem_Icc.mp j.1).1
  have tn := (mem_Icc.mp j.1).2
  have c : 0 < R n := by
    simp only [R,h,Nat.sub_zero]
    positivity
  have d := (c.trans_le (u' n na)).trans_eq j.2.symm
  have f : 0 < p 0 - p t := by
    by_contra! e
    rw [show R t=0 by simp [R,show p 0-p t=0 by omega]] at d
    exact lt_irrefl _ d
  let y := p 0-p t
  have e : p 0=y+p t := (Nat.sub_add_cancel (by omega : p t ≤ p 0)).symm
  have r (i : ℕ) (hi : i ∈ A) : p 0*t ≤ p i*t+i*y ∧
      (t < i → p 0*t < p i*t+i*y) := by
    have v : 0 < i := (mem_Icc.mp hi).1
    have z := (u' i hi).trans_eq j.2.symm
    have w : (p 0 - p i)*t+p i*t=p 0*t := by
      rw [← add_mul,Nat.sub_add_cancel (u.1 (by omega))]
    have a : (0:ℚ) < i := by exact_mod_cast v
    have b' : (0:ℚ) < t := by exact_mod_cast t1
    constructor
    · have m : (p 0-p i)*t ≤ y*i := by
        exact_mod_cast (div_le_div_iff₀ a b').mp z
      nlinarith
    intro ti
    have m : (p 0-p i)*t < y*i := by
      have l : R i < R t := lt_of_le_of_ne z fun eq =>
        ti.not_ge (le_max' U i (mem_filter.mpr ⟨hi,eq.trans j.2⟩))
      exact_mod_cast (div_lt_div_iff₀ a b').mp l
    nlinarith
  have q (i : ℕ) (hi : n < i) : p 0*t < p i*t+i*y := by
    have w := (r n na).1
    rw [h,zero_mul, zero_add] at w
    have z := Nat.mul_lt_mul_of_pos_right hi f
    exact (w.trans_lt z).trans_le (Nat.le_add_left _ _)
  refine ⟨(t,y),tn,⟨t1,f⟩,e,?_,?_⟩
  · intro i
    by_cases x : n < i
    · exact (q i x).le
    by_cases l : i = 0
    · simp [l]
    exact (r i (mem_Icc.mpr ⟨by omega,by omega⟩)).1
  intro i ti
  change t < i at ti
  by_cases x : n < i
  · exact q i x
  exact (r i (mem_Icc.mpr ⟨by omega,by omega⟩)).2 ti

theorem chain_exists (u : Concave p) (h : p n = 0) :
    ∃ l : Chain, Good l ∧ path l = p := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases e : p 0 = 0
    · refine ⟨[],empty,?_⟩
      funext i
      exact le_antisymm (Nat.zero_le _) ((u.1 (Nat.zero_le i)).trans e.le)
    obtain ⟨f,ft,c⟩ := exists_corner u h (by omega)
    let q (i : ℕ) := p (f.1+i)
    have w : Concave q := by
      refine ⟨fun i j ij => u.1 (Nat.add_le_add_left ij _),?_⟩
      intro i j k a b
      simpa [q,Nat.add_sub_add_left] using u.2 (f.1+i) (f.1+j) (f.1+k)
        (Nat.add_lt_add_left a _) (Nat.add_lt_add_left b _)
    have a := c.1.1
    obtain ⟨t,g,eq⟩ := ih (n-f.1) (by omega) w (by simp [q,Nat.add_sub_of_le ft,h])
    have i : Good (f::t) := by
      refine good_cons.mpr ⟨c.1,g,?_⟩
      cases t with
      | nil => simp
      | cons y t =>
        have d := corner_path g
        rw [eq] at d
        have r := d.2.1
        simp only [q,add_zero] at r
        have j : slope y < slope f := by
          rw [slope_lt c.1 d.1]
          have v := c.2.2.2 (f.1+y.1) (Nat.lt_add_of_pos_right d.1.1)
          rw [c.2.1,r] at v
          nlinarith
        exact List.forall_mem_cons.mpr ⟨j,fun z hz => ((good_cons.mp g).2.2 z hz).trans j⟩
    refine ⟨f::t,i,?_⟩
    funext x
    rw [path]
    split
    · rename_i hx
      have d : height t = p f.1 := by rw [← path_zero g,eq]; simp [q]
      rw [d,segment_eq u c hx]
    rename_i hx
    simp only [eq,q,Nat.add_sub_of_le (le_of_not_gt hx)]
end ConeCount

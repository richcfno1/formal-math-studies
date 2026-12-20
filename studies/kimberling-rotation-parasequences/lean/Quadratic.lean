import Pell
noncomputable section
namespace Para
open Finset

def point (p q j : ℕ) := q-p*j%q

theorem point_bounds {q : ℕ} (hq : 0 < q) (p j : ℕ) :
    0 < point p q j ∧ point p q j ≤ q := by
  have h := Nat.mod_lt (p*j) hq
  unfold point
  omega

theorem Pell.residue {p q : ℕ} (h : Pell p q) (hq : 0 < q) (j : ℕ) :
    ∃ d : ℤ, (p:ℝ)*point p q j = (j:ℝ) + q*d := by
  let k := p*j/q+1
  have hu := Nat.mod_lt (p*j) hq
  have hv := Nat.div_add_mod (p*j) q
  have hw : point p q j+p*j=q*k := by
    unfold point k
    rw [mul_add,mul_one]
    omega
  have he : (p:ℝ)^2+1=2*(q:ℝ)^2 := by exact_mod_cast (show p^2+1=2*q^2 from h)
  have hf : (point p q j:ℝ)+p*j=q*k := by exact_mod_cast hw
  refine ⟨(p:ℤ)*k-2*(q:ℤ)*j,?_⟩
  push_cast
  nlinarith only [congrArg (fun s : ℝ => s*j) he,congrArg (fun s : ℝ => p*s) hf]

theorem Pell.cell {p q j : ℕ} (h : Pell p q) (hj : j < q) :
    (j:ℝ) ≤ q*z root (point p q j) ∧ q*z root (point p q j) < (j:ℝ)+1 := by
  let u := point p q j
  have hq : 0 < q := by omega
  have hq' : 0 < (q:ℝ) := by positivity
  obtain ⟨d,hd⟩ := h.residue hq j
  obtain ⟨h1,h2⟩ := h.error hq
  obtain ⟨h3,h4⟩ := point_bounds hq p j
  have h5 : 0 ≤ (u:ℝ) := Nat.cast_nonneg u
  have h6 : (u:ℝ) ≤ q := by exact_mod_cast h4
  have e : (q:ℝ)*(u*root-d)=j+(q*root-p)*u := by unfold u;linarith only [hd]
  have l : (j:ℝ) ≤ q*(u*root-d) := by rw [e];exact le_add_of_nonneg_right (mul_nonneg h1.le h5)
  have g : (q:ℝ)*(u*root-d)<(j:ℝ)+1 := by
    rw [e]
    exact add_lt_add_right ((mul_le_mul_of_nonneg_left h6 h1.le).trans_lt h2) _
  have v : 0 ≤ (u:ℝ)*root-d := by
    exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans l) hq'
  have w : (u:ℝ)*root-d < 1 := by
    have hj' : (j:ℝ)+1 ≤ q := by exact_mod_cast hj
    exact lt_of_mul_lt_mul_left (by linarith only [g,hj'] : (q:ℝ)*(u*root-d)<q*1) hq'.le
  have hZ : z root u = u*root-d := by
    rw [z,← sub_add_cancel ((u:ℝ)*root) (d:ℝ),Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨v,w⟩]
    ring
  change (j:ℝ) ≤ q*z root u ∧ q*z root u < (j:ℝ)+1
  rw [hZ]
  exact ⟨l,g⟩

theorem Pell.grid {p q m : ℕ} (h : Pell p q) (hm : 0 < m)
    (hl : 4*m*(m+2) ≤ q) : Reserve (link root) m q := by
  have hu : m < q := by nlinarith
  have hq : 0 < q := by omega
  have point_lt (i j : ℕ) (hij : i < j) (hj : j ≤ m) :
      point p q i ≠ point p q j := by
    have h' := (h.cell (hij.trans (hj.trans_lt hu))).2
    have h'' := (h.cell (hj.trans_lt hu)).1
    have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    intro he
    rw [he] at h'
    linarith
  refine ⟨point p q,?_,?_⟩
  · intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    rcases lt_trichotomy i j with f|f|f
    · exact (point_lt i j f (by omega) e).elim
    · exact f
    · exact (point_lt j i f (by omega) e.symm).elim
  · intro j hj
    have lo := (h.cell (hj.trans_lt hu)).2
    obtain ⟨u,v⟩ := point_bounds hq p j
    refine ⟨small_shield root u ?_,v⟩
    have hg := rotation_gap hm
    have hp : 0 ≤ 1 - z root m := sub_nonneg.mpr (z_bounds root m).2.le
    have hn : (j:ℝ) ≤ m := by exact_mod_cast hj
    have hs : 4*(m:ℝ)*(m+2) ≤ (q:ℝ) := by exact_mod_cast hl
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (q:ℝ) by positivity)
    nlinarith only [lo,hn,mul_le_mul_of_nonneg_right hs hp,
      mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (m:ℝ)+2)]

theorem quadratic {r : ℕ → ℕ} (hr : Run (link root) r) (m : ℕ) (hm : 0 < m) :
    ∃ i < 56*m*(m+2)+6, r i=m := by
  obtain ⟨p,q,h,h1,h2⟩ := pell_grid (4*m*(m+2)) (by positivity)
  obtain ⟨i,hi,e⟩ := hr.cover hm (by nlinarith : m ≤ q) (h.grid hm h1)
  exact ⟨i,by nlinarith,e⟩

end Para

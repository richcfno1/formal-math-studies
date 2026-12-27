import Pattern

noncomputable section
namespace WaveGain
open Finset

open scoped Classical
variable {S : Type} [Fintype S] (F : Frame S) (u : S → Tag) {H : ℝ}

def Realized := ∃ x, (∀ i, 0 < x i) ∧ Wave F (field u x)
def AtRange (H : ℝ) := ∃ x, Box H x ∧ Wave F (field u x)
def Pass := Local F u ∧ Loops (close (edges F u))

theorem range_test (hH : 1 ≤ H) :
    AtRange F u H ↔ Pass F u ∧ cmp (OpenTop (edges F u)) (peak (edges F u)) H := by
  have eq : AtRange F u H ↔ Local F u ∧ Assign (edges F u) H := by
    constructor
    · rintro ⟨x,bx,hx⟩
      obtain ⟨h,g⟩ := (factorization F u
        (fun i => lt_of_lt_of_le zero_lt_one (bx i).1)).mp hx
      exact ⟨h,x,bx,g⟩
    · rintro ⟨h,x,bx,g⟩
      exact ⟨x,bx,(factorization F u (fun i => lt_of_lt_of_le zero_lt_one (bx i).1)).mpr
        ⟨h,g⟩⟩
  rw [eq,sharp hH,Pass,and_assoc]

theorem realization : Realized F u ↔ Pass F u := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨h1,h2⟩ := (factorization F u hx).mp h
    exact ⟨h1,check_loops hx (sweep_ok _ h2)⟩
  · intro p
    have hh : 1 ≤ peak (edges F u)+1 := by linarith [one_le_peak (edges F u)]
    obtain ⟨x,hx,h⟩ := (range_test F u hh).mpr ⟨p,cmp_open _ (by linarith)⟩
    exact ⟨x,fun i => lt_of_lt_of_le zero_lt_one (hx i).1,h⟩

theorem cycles : Realized F u ↔ Local F u ∧ Consistent (edges F u) := by
  rw [realization, Pass, loop_criterion]

def Candidate (D : S → Prop) :=
  (∃ i, u i ≠ none) ∧ (∀ i, D i → u i = none) ∧ Pass F u

def Silent (D : S → Prop) (x : S → ℝ) := (∃ i, x i ≠ 0) ∧ ∀ i, D i → x i = 0

def Observable (D : S → Prop) :=
  ∀ (M : Medium S) (x y : S → ℝ), Solves F M x → Solves F M y →
    (∀ i, D i → x i = y i) → x = y

theorem silence (D : S → Prop) :
    ¬ Observable F D ↔ ∃ z, Silent D z ∧ Wave F z := by
  constructor
  · intro h
    unfold Observable at h
    push Not at h
    obtain ⟨M,x,y,hx,hy,h,e⟩ := h
    have : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact e (funext hn)
    obtain ⟨i,hi⟩ := this
    exact ⟨x-y,⟨⟨i,sub_ne_zero.mpr hi⟩, fun j hj => sub_eq_zero.mpr (h j hj)⟩,M,
      subtract F hx hy⟩
  · rintro ⟨z,⟨⟨i,hi⟩,hz⟩,M,h⟩ ho
    have hzero : Solves F M 0 := by simpa using subtract F h h
    have he := ho M z 0 h hzero hz
    exact hi (congrFun he i)

omit [Fintype S] in
theorem split_sign (x : S → ℝ) :
    ∃ v : S → Tag, ∃ a : S → ℝ, (∀ i, 0 < a i) ∧ field v a = x := by
  let v (i : S) : Tag :=
    if x i = 0 then none else if x i > 0 then some true else some false
  let a (i : S) := if x i = 0 then (1:ℝ) else |x i|
  refine ⟨v,a,?_,?_⟩
  · intro i
    unfold a
    split
    · exact zero_lt_one
    · exact abs_pos.mpr (by assumption)
  · ext i
    rcases lt_trichotomy (x i) 0 with h|h|h
    · simp [field,signs,v,a,sign,h.ne,h.not_gt,abs_of_neg h]
    · simp [field,signs,v,a,sign,h]
    · simp [field,signs,v,a,sign,h,h.ne',abs_of_pos h]

theorem sensor_test (D : S → Prop) :
    ¬ Observable F D ↔ ∃ v, Candidate F v D := by
  rw [silence]
  constructor
  · rintro ⟨z,⟨⟨i,hi⟩,hz⟩,h⟩
    obtain ⟨v,a,ha,rfl⟩ := split_sign z
    exact ⟨v,⟨i,mt (field_zero v ha i).mpr hi⟩,
      fun j hj => (field_zero v ha j).mp (hz j hj), (realization F v).mp ⟨a,ha,h⟩⟩
  · rintro ⟨v,⟨i,hi⟩,hv,h⟩
    obtain ⟨a,ha,h⟩ := (realization F v).mpr h
    exact ⟨field v a,⟨⟨i,mt (field_zero v ha i).mp hi⟩,
      fun j hj => (field_zero v ha j).mpr (hv j hj)⟩,h⟩


def Dynamic (H : ℝ) (z : S → ℝ) := ∀ i j, z i ≠ 0 → |z j| ≤ H * |z i|

theorem scale_wave {z : S → ℝ} (h : Wave F z) (c : ℝ) :
    Wave F (fun i => z i / c) := by
  obtain ⟨M,h⟩ := h
  refine ⟨M,?_⟩
  intro i
  have eq (j : S) : spatial F (fun i => z i / c) i j = spatial F z i j / c := by
    unfold spatial
    split <;> simp
  simp_rw [eq]
  simp only [temporal,div_eq_mul_inv, ← mul_assoc, ← sum_mul, ← add_mul]
  exact congrArg (· * c⁻¹) (h i)

theorem normalized {D : S → Prop} {z : S → ℝ} (hH : 1 ≤ H) (hs : Silent D z)
    (hd : Dynamic H z) (h : Wave F z) :
    ∃ v, Candidate F v D ∧ AtRange F v H := by
  obtain ⟨⟨j,hj⟩,hs⟩ := hs
  let live := univ.filter fun i => z i ≠ 0
  obtain ⟨k,hk,hmin⟩ := exists_min_image live (fun i => |z i|)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hne := (mem_filter.mp hk).2
  have hp := abs_pos.mpr hne
  let y (i : S) := z i / |z k|
  have he (i : S) : y i = 0 ↔ z i = 0 := by simp [y,hp.ne']
  let v (i : S) : Tag :=
    if y i = 0 then none else if y i > 0 then some true else some false
  let a (i : S) := if y i = 0 then (1:ℝ) else |y i|
  have hb : Box H a := by
    intro i
    unfold a
    split
    · exact ⟨le_rfl,hH⟩
    next hi =>
      have hzi := mt (he i).mpr hi
      rw [show y i = z i / |z k| from rfl,abs_div,abs_abs,le_div_iff₀ hp,
        div_le_iff₀ hp,one_mul]
      exact ⟨hmin i (mem_filter.mpr ⟨mem_univ _,hzi⟩),hd k i hne⟩
  have hf : field v a = y := by
    ext i
    rcases lt_trichotomy (y i) 0 with g|g|g
    · simp [field,signs,v,a,sign,g.ne,g.not_gt,abs_of_neg g]
    · simp [field,signs,v,a,sign,g]
    · simp [field,signs,v,a,sign,g,g.ne',abs_of_pos g]
  have hr : AtRange F v H := ⟨a,hb,by rw [hf]; exact scale_wave F h _⟩
  have hv (i : S) : v i = none ↔ z i = 0 := by
    rw [← he]
    unfold v
    split_ifs <;> simp_all only
  exact ⟨v,⟨⟨j,mt (hv j).mp hj⟩,fun i hi => (hv i).mpr (hs i hi),
    ((range_test F v hH).mp hr).1⟩,hr⟩

end WaveGain

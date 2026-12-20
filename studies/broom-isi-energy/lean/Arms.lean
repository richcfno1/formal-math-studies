import BroomMatrix

/-! Orthogonal contrasts on five arms separate the two local matrices. -/
namespace ISI
open Finset Matrix
open scoped Classical
noncomputable section
def mode (i x : U) : ℝ :=
  if i=0 ∨ x < i then 1 else if x=i then -(i.val : ℝ) else 0

def shift (i : U) : ℝ := if i=0 then 10 else -5/2

theorem mode_start (i : U) : mode i 0 = 1 := by fin_cases i <;> norm_num [mode]

theorem mode_orth (i j : U) (ne : i ≠ j) : dot (mode i) (mode j) = 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [dot,Fin.sum_univ_succ,mode]

theorem action (i x : U) :
    (∑ y : U, (if x ≠ y then (5:ℝ)/2 else 0)*mode i y) = mode i x * shift i := by
  fin_cases i <;> fin_cases x <;> norm_num [Fin.sum_univ_succ,mode,shift]

def tensor (u : U → ℝ) (v : Z → ℝ) (j : V) := u j.1 * v j.2

theorem factored (u r : U → ℝ) (v s : Z → ℝ) :
    dot (tensor u v) (tensor r s) = (dot u r)*(dot v s) := by
  unfold dot tensor
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by dsimp; ring

theorem block_action (t : ℕ) (c : ℝ) (x : Z) (u : Z → ℝ) :
    (∑ y, block t c x y*u y) = (∑ y, block t 0 x y*u y) +
      (if x=0 then c*u 0 else 0) := by
  have f (y : Z) : block t c x y * u y = block t 0 x y * u y +
      (if y=0 then (if x=0 then c*u 0 else 0) else 0) := by
    by_cases q : y=0
    · subst y
      by_cases h : x=0 <;> simp [block,h,add_mul]
    · simp [block,q]
  simp_rw [f]
  rw [sum_add_distrib]
  simp

theorem lift (t : ℕ) (i : U) {v : Z → ℝ} {d : ℝ}
    (h : Eigen (block t (shift i)) v d) : Eigen (full t) (tensor (mode i) v) d := by
  rintro ⟨x,y⟩
  have row (a : U) (b : Z) :
      full t (x,y) (a,b) * tensor (mode i) v (a,b) =
      (if x=a then mode i x*(block t 0 y b * v b) else 0) +
      (if b=0 then ((if x ≠ a then (5:ℝ)/2 else 0)*mode i a)*(if y=0 then v 0 else 0)
       else 0) := by
    by_cases e : x=a
    · subst a; simp [full,tensor]; ring
    by_cases g : y=0 <;> by_cases q : b=0 <;> simp [full,tensor,e,g,q]; ring
  rw [Fintype.sum_prod_type]
  simp_rw [row,sum_add_distrib]
  have left :
      (∑ a, ∑ b, if x=a then mode i x*(block t 0 y b * v b) else 0) =
      mode i x*(∑ b, block t 0 y b*v b) := by
    rw [sum_comm,mul_sum]
    simp
  rw [left]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,← sum_mul,action]
  have q := h y
  rw [block_action] at q
  change _ = mode i x * v y * d
  rw [mul_assoc (mode i x) (v y) d,← q]
  split <;> ring

structure Frame (t : ℕ) (c : ℝ) where
  list : Z → ℝ
  vec : Z → Z → ℝ
  eigen : ∀ j, Eigen (block t c) (vec j) (list j)
  nonzero : ∀ j, ∃ i, vec j i ≠ 0
  ortho : ∀ j k, j ≠ k → dot (vec j) (vec k) = 0

def Frame.total {t : ℕ} {c : ℝ} (b : Frame t c) := ∑ j, |b.list j|

theorem collect (t : ℕ) (f : ∀ i, Frame t (shift i)) :
    (full t).charpoly.roots.card = 35 ∧ value (full t) = ∑ i, (f i).total := by
  let v (p : V) := tensor (mode p.1) ((f p.1).vec p.2)
  let d (p : V) := (f p.1).list p.2
  have h (p : V) := lift t p.1 ((f p.1).eigen p.2)
  have nz (p : V) : ∃ x, v p x ≠ 0 := by
    obtain ⟨z,r⟩ := (f p.1).nonzero p.2
    exact ⟨(0,z),by simp [v,tensor,mode_start,r]⟩
  have ort (p q : V) (ne : p ≠ q) : dot (v p) (v q) = 0 := by
    obtain ⟨i,j⟩ := p
    obtain ⟨a,b⟩ := q
    by_cases u : i=a
    · subst a
      have jb : j ≠ b := by simpa using ne
      simp [v,factored,(f i).ortho j b jb]
    · simp [v,factored,mode_orth i a u]
  obtain ⟨sz,val⟩ := basis_value _ v d h nz ort
  exact ⟨sz,by rw [val,Fintype.sum_prod_type];rfl⟩

theorem combine (t : ℕ) (p : Frame t 10) (q : Frame t (-5/2)) :
    (full t).charpoly.roots.card = 35 ∧ value (full t) = p.total+4*q.total := by
  let f (i : U) : Frame t (shift i) := by
    unfold shift
    split
    · exact p
    · exact q
  refine ⟨(collect t f).1,?_⟩
  rw [(collect t f).2]
  simp only [Fin.sum_univ_succ]
  change p.total+(q.total+(q.total+(q.total+(q.total+0)))) = _
  ring

end
end ISI

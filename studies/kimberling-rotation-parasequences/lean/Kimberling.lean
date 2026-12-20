import Example

namespace Para

/-- The mex in the printed Definition 16 excludes all zero entries. -/
def Mex (P : ℕ → Prop) (n : ℕ) := 0 < n ∧ ¬P n ∧ ∀ m, 0 < m → m < n → P m

structure Literal (a b : ℕ → ℕ) : Prop where
  start : a 0=1 ∧ b 0=1
  move (i : ℕ) : Mex (fun m => link root m (a i)) (a (i+1)) ∧
    Mex (fun n => link root (b i) n) (b (i+1))

theorem Mex.unique {P : ℕ → Prop} {i j : ℕ} (hi : Mex P i) (hj : Mex P j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2.1 (hj.2.2 _ hi.1 h)).elim
  · exact h
  · exact (hj.2.1 (hi.2.2 _ hj.1 h)).elim

def alternating (i : ℕ) := i%2+1

theorem literal_exists : Literal alternating alternating := by
  refine ⟨⟨rfl,rfl⟩,fun i => ?_⟩
  have a : link root 1 1 := (test_correct (by decide) (by decide)).2 (by decide)
  have b : ¬link root 2 1 := by rw [test_correct (by decide) (by decide)];decide
  have c : ¬link root 1 2 := by rw [test_correct (by decide) (by decide)];decide
  rcases (show alternating i=1 ∧ alternating (i+1)=2 ∨
      alternating i=2 ∧ alternating (i+1)=1 by unfold alternating;omega) with
    ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [hi,hj]
    have f : ∀ m : ℕ, 0 < m → m < 2 → m=1 := by omega
    exact ⟨⟨by decide,b,fun m h k => by rw [f m h k];exact a⟩,
      ⟨by decide,c,fun m h k => by rw [f m h k];exact a⟩⟩
  · rw [hi,hj]
    exact ⟨⟨by decide,c,by intro m h k;omega⟩,⟨by decide,b,by intro m h k;omega⟩⟩

theorem literal_solution {a b : ℕ → ℕ} (h : Literal a b) (i : ℕ) :
    a i = alternating i ∧ b i = alternating i := by
  induction i with
  | zero => exact h.start
  | succ i ih =>
    obtain ⟨u,v⟩ := h.move i
    rw [ih.1] at u
    rw [ih.2] at v
    exact ⟨u.unique (literal_exists.move i).1,v.unique (literal_exists.move i).2⟩

theorem literal_omits_three {a b : ℕ → ℕ} (h : Literal a b) (i : ℕ) : a i ≠ 3 ∧ b i ≠ 3 := by
  rw [(literal_solution h i).1,(literal_solution h i).2]
  unfold alternating
  omega

theorem index_side (r : ℕ → ℕ) (i : ℕ) :
    ∃ k, 2*k ≤ i+1 ∧ (r i=left r k ∨ r i=right r k) := by
  by_cases h : i%2=0
  · refine ⟨i/2,by omega,Or.inr ?_⟩
    rw [right,show 2*(i/2)=i by omega]
  · refine ⟨i/2+1,by omega,Or.inl ?_⟩
    rw [left,show 2*(i/2+1)-1=i by omega]

theorem example22 {r : ℕ → ℕ} (h : Run (link root) r) (m : ℕ) (hm : 0 < m) :
    ∃ k ≤ 28*m*(m+2)+3, left r k=m ∨ right r k=m := by
  obtain ⟨i,hi,e⟩ := quadratic h m hm
  obtain ⟨k,hk,d⟩ := index_side r i
  exact ⟨k,by nlinarith,d.imp (fun u => u.symm.trans e) (fun u => u.symm.trans e)⟩

theorem all_rotations (α : ℝ) : ∃! r : ℕ → ℕ,
    Run (link α) r ∧ ∀ m : ℕ, 0 < m → ∃! i, r i=m := by
  have h := canonical (rotation_rich α)
  refine ⟨_,⟨h,fun m hm => ?_⟩,fun _ g => unique g.1 h⟩
  obtain ⟨i,e⟩ := rotation_complete α h m hm
  exact ⟨i,e,fun j g => h.injective (g.trans e.symm)⟩

theorem kimberling :
    (∃! r, Run (link root) r) ∧
    (∀ r, Run (link root) r → ∀ m : ℕ, 0 < m →
      ∃ k ≤ 28*m*(m+2)+3, left r k=m ∨ right r k=m) ∧
    Literal alternating alternating ∧
    (∀ a b, Literal a b → ∀ i, a i ≠ 3 ∧ b i ≠ 3) :=
  ⟨well_defined (rotation_rich root),fun _ hr => example22 hr,literal_exists,
    fun _ _ h i => literal_omits_three h i⟩

end Para

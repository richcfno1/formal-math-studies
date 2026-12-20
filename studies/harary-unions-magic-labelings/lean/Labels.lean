import Basis

namespace Magic

variable {α β : Type} {m n t : ℕ} {f : α → ℕ} {g : β → ℕ}

def Rank (n : ℕ) (f : α → ℕ) := (∀ i, f i < n) ∧ Function.Injective f

theorem rank_range [Fintype α] (c : Fintype.card α=n) (h : Rank n f)
    (k : ℕ) : (∃ i, f i=k) ↔ k < n := by
  constructor
  · rintro ⟨i,rfl⟩
    exact h.1 _
  intro hk
  let a : α → Fin n := fun i => ⟨f i,h.1 i⟩
  have b : Function.Bijective a := (Fintype.bijective_iff_injective_and_card a).mpr
    ⟨fun _ _ e => h.2 (congrArg Fin.val e),by simp [c]⟩
  obtain ⟨i,r⟩ := b.2 ⟨k,hk⟩
  exact ⟨i,congrArg Fin.val r⟩

theorem rank_shift [Fintype α] (c : Fintype.card α=n) (h : Rank n f) (r : ℕ) :
    interval (fun i => r+1+f i) r n ∧ Function.Injective (fun i => r+1+f i) := by
  refine ⟨?_,fun _ _ e => h.2 (Nat.add_left_cancel e)⟩
  intro k
  constructor
  · rintro ⟨i,rfl⟩
    have := h.1 i
    dsimp only
    omega
  intro p
  obtain ⟨i,r⟩ := (rank_range c h (k-r-1)).mpr (by omega)
  exact ⟨i,by dsimp only; omega⟩

theorem rank_reflect [Fintype α] (c : Fintype.card α=n) (h : Rank n f) (r : ℕ) :
    interval (fun i => r+n-f i) r n ∧ Function.Injective (fun i => r+n-f i) := by
  refine ⟨?_,?_⟩
  · intro k
    constructor
    · rintro ⟨i,rfl⟩
      have := h.1 i
      dsimp only
      omega
    intro p
    obtain ⟨i,s⟩ := (rank_range c h (r+n-k)).mpr (by omega)
    exact ⟨i,by dsimp only; omega⟩
  intro i j e
  have := h.1 i
  have := h.1 j
  dsimp at e
  exact h.2 (by omega)

theorem join {r s : ℕ} (p : interval f r n) (q : interval g s m)
    (a : Function.Injective f) (b : Function.Injective g)
    (d : (r=0 ∧ s=n) ∨ (s=0 ∧ r=m)) :
    Function.Injective (Sum.elim f g) ∧ interval (Sum.elim f g) 0 (n+m) := by
  have A (i) := (p (f i)).mp ⟨i,rfl⟩
  have B (i) := (q (g i)).mp ⟨i,rfl⟩
  refine ⟨?_,?_⟩
  · rintro (i|i) (j|j) w <;> simp only [Sum.elim_inl,Sum.elim_inr] at w
    · exact congrArg Sum.inl (a w)
    · have := A i; have := B j; omega
    · have := B i; have := A j; omega
    exact congrArg Sum.inr (b w)
  intro k
  constructor
  · rintro ⟨i|i,rfl⟩
    · simp only [Sum.elim_inl]; have := A i; omega
    simp only [Sum.elim_inr]; have := B i; omega
  intro h
  by_cases e : r < k ∧ k ≤ r+n
  · obtain ⟨i,w⟩ := (p k).mpr e
    exact ⟨.inl i,w⟩
  obtain ⟨i,w⟩ := (q k).mpr (by omega)
  exact ⟨.inr i,w⟩

def SumRule (x : Edge t → ℕ) (y : Vertex t → ℕ) :=
  ∀ i j, x (i,star j 0)+x (i,star j 1)+x (i,star j 2)+1=7*t+y (i,j)

def Registered (x : Edge t → ℕ) :=
    (∃ V, Total V (fun i => 0+1+x i) (17*t+2) ∧ interval (fun i => 0+1+x i) 0 (6*t)) ∧
    (∃ V, Total V (fun i => 4*t+1+x i) (23*t+2) ∧ interval V 0 (4*t))

theorem registered {x : Edge t → ℕ} {y : Vertex t → ℕ} (e : Rank (6*t) x)
    (v : Rank (4*t) y) (l : SumRule x y) : Registered x := by
  have ve : Fintype.card (Vertex t)=4*t := by simp [mul_comm]
  have ee : Fintype.card (Edge t)=6*t := by simp [mul_comm]
  constructor
  · obtain ⟨a,b⟩ := rank_reflect ve v (6*t)
    obtain ⟨c,d⟩ := rank_shift ee e 0
    obtain ⟨q,w⟩ := join a c b d (Or.inr ⟨rfl,rfl⟩)
    rw [show 4*t+6*t=10*t by omega] at w
    refine ⟨_,⟨q,w,?_⟩,c⟩
    rintro ⟨i,j⟩
    have := l i j
    have := v.1 (i,j)
    simp [value,Fin.sum_univ_succ]
    omega
  obtain ⟨a,b⟩ := rank_reflect ve v 0
  obtain ⟨c,d⟩ := rank_shift ee e (4*t)
  obtain ⟨q,w⟩ := join a c b d (Or.inl ⟨rfl,rfl⟩)
  rw [show 4*t+6*t=10*t by omega] at w
  refine ⟨_,⟨q,w,?_⟩,a⟩
  rintro ⟨i,j⟩
  have := l i j
  have := v.1 (i,j)
  simp [value,Fin.sum_univ_succ]
  omega

theorem labels {x : Edge t → ℕ} {y : Vertex t → ℕ} (e : Rank (6*t) x)
    (v : Rank (4*t) y) (l : SumRule x y) : ESuper t (17*t+2) ∧ VSuper t (23*t+2) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := registered e v l
  exact ⟨⟨a,_,b⟩,⟨c,_,d⟩⟩

end Magic

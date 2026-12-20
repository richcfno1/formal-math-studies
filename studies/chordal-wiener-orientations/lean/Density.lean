import Geodesic

namespace Wiener
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G D : Rel V} {x y z : V} {n m : ℕ}

structure Frame (D : Rel V) (z : V) (M : ℕ) (p : ℕ → V) : Prop where
  apex : p 0 = z
  level : ∀ i, i ≤ M → h D z (p i) = i
  step : ∀ i, 1 ≤ i → i < M → D (p (i+1)) (p i)
  ceiling : ∀ u, t D z u ≤ M

variable {M : ℕ} {p : ℕ → V}

theorem make_frame (s : Strong D) (e : h D z x = M) (ce : ∀ u, t D z u ≤ M) :
    ∃ p, Frame D z M p := by
  obtain ⟨q,c,_⟩ := (s x z).shortest.chain rfl
  refine ⟨fun i => if i=0 then z else q (i+1),?_⟩
  constructor
  · simp
  · intro i hi
    split
    · subst i; simp [h,dist_self]
    · unfold h at *
      rw [c.levels (i+1) (by omega)]
      omega
  · intro i lo hi
    simp only [ite_eq_right (show i+1 ≠ 0 by omega),ite_eq_right (show i ≠ 0 by omega)]
    apply c.step
    unfold h at e; omega
  · exact ce

theorem Frame.inj (c : Frame D z M p) {i j : ℕ} (a : i ≤ M) (b : j ≤ M)
    (e : p i = p j) : i = j :=
  (c.level i a).symm.trans ((congrArg (h D z) e).trans (c.level j b))

theorem Frame.distance (c : Frame D z M p) (i : ℕ) (a : 1 ≤ i) (b : i ≤ M) :
    Wiener.dist D (p i) z = i+1 := by
  have ht := c.level i b
  unfold h at ht
  omega

theorem Frame.desc (c : Frame D z M p) (s : Strong D) (i j : ℕ)
    (a : 1 ≤ i) (lo : i ≤ j) (hi : j ≤ M) : dist D (p j) (p i) ≤ j-i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j+1
    · simp [e,dist_self]
    · have d := (Walk.one (c.step j (by omega) hi)).bound
      have b := s.tri (p (j+1)) (p j) (p i)
      have f := ih (by omega) (by omega)
      omega

theorem Frame.total (c : Frame D z M p) (b : Hub D z) (s : Strong D)
    (i : ℕ) (hi : i ≤ M) : t D z (p i) = i := by
  unfold t
  by_cases e : i = 0
  · simp [e,c.apex,h,dist_self]
  have a := b.split s (p i)
  have d := c.level i hi
  omega

theorem Frame.height_bound [Fintype V] (c : Frame D z M p)
    (size : Fintype.card V = n+1) : M ≤ n := by
  have le : (range (M+1)).card ≤ (univ : Finset V).card :=
    card_le_card_of_injOn p (fun _ _ => mem_univ _)
      (fun _ a _ b => c.inj (Nat.le_of_lt_succ (mem_range.mp a))
        (Nat.le_of_lt_succ (mem_range.mp b)))
  simpa [size] using le

def F (n i : ℕ) : ℤ := 2*((n:ℤ)+1)*i - (i:ℤ)*((i:ℤ)+1)

theorem F_mono {i j : ℕ} (a : i ≤ j) (b : j ≤ n) : F n i ≤ F n j := by
  have h1 : 0 ≤ (j:ℤ)-i := by omega
  have h2 : 0 ≤ 2*(n:ℤ)+1-j-i := by omega
  unfold F
  nlinarith [mul_nonneg h1 h2]

theorem F_sum (n M : ℕ) :
    3*∑ i ∈ range (M+1), F n i =
    (M:ℤ)*(M+1)*(3*n+1-(M:ℤ)) := by
  induction M with
  | zero => simp [F]
  | succ M ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold F
    push_cast
    ring

theorem Frame.max_sum [Fintype V] (c : Frame D z M p) (b : Hub D z) (s : Strong D)
    (size : Fintype.card V = n+1) :
    3*(∑ u, F n (t D z u)) + 2*((n:ℤ)-M)^3 ≤ (n:ℤ)*(n+1)*(2*n+1) := by
  have ht := c.height_bound size
  have le : (∑ i ∈ range (M+1), (F n M - F n i)) ≤
      ∑ u, (F n M - F n (t D z u)) := by
    apply sum_injected (p:=p)
    · intro u; exact sub_nonneg.mpr (F_mono (c.ceiling u) ht)
    · intro i hi j hj
      exact c.inj (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
    · intro i hi
      rw [c.total b s i (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp only [sum_sub_distrib,sum_const,card_range,card_univ,size,nsmul_eq_mul] at le
  push_cast at le
  have f := F_sum n M
  have np : (0:ℤ) ≤ n-M := by omega
  unfold F at *
  nlinarith only [f,le,np,sq_nonneg ((n:ℤ)-M)]

variable [Fintype V]
theorem sum_pair (s : Strong D) (b : Hub D z) (size : Fintype.card V = n+1) :
    W D + ∑ u, gain D z u + ∑ u, ∑ v, saving D z u v +
      ∑ u, ∑ v, saving (rev D) z u v ≤
    ∑ u, ((n:ℤ)+1)*(t D z u) + 2*((n:ℤ)+1)^2 := by
  have f := sum_le_sum (s:=univ) fun u _ =>
    sum_le_sum (s:=univ) fun v _ => pair_bound b s u v
  simp only [sum_add_distrib] at f
  rw [sum_comm (f:=fun u v => saving (rev D) z v u)] at f
  simp only [sum_const,card_univ,size,nsmul_eq_mul] at f
  unfold gain W t
  simp only [Int.natCast_add,mul_add,sum_add_distrib]
  simp only [← mul_sum,Int.natCast_add,Int.natCast_one] at f ⊢
  linarith

theorem sum_global (s : Strong D) (b : Hub D z) (size : Fintype.card V = n+1) :
    2*(W D + ∑ u, gain D z u) ≤
      (∑ u, F n (t D z u)) + 4*((n:ℤ)+1)^2 := by
  have f := sum_pair s b size
  have l := sum_le_sum (s:=univ) fun u _ => show
      2*((n:ℤ)+1)*t D z u ≤ F n (t D z u) +
      2*(∑ v, saving D z u v) + 2*(∑ v, saving (rev D) z u v) by
    have f1 := row_bound s z u
    have f2 := row_bound s.reverse z u
    unfold F t
    rcases b.split s u with a | a
    · rw [a,Nat.zero_add]
      rw [a] at f1
      simp only [Int.natCast_zero,zero_mul] at f1
      linarith
    · rw [a,Nat.add_zero]
      rw [a] at f2
      simp only [Int.natCast_zero,zero_mul] at f2
      linarith
  simp only [sum_add_distrib,← mul_sum] at l f
  linarith

/-- A near-extremal strong cone has almost all vertices on one geodesic.
    The second assertion caps the cumulative extra slack. -/
theorem Frame.density (c : Frame D z M p) (s : Strong D) (b : Hub D z)
    (size : Fintype.card V = n+1) (huge : 10^20 ≤ n)
    (large : (n:ℤ)^3 - 3*(n:ℤ)^2 ≤ 3*W D) :
    10000*(n-M) ≤ n ∧ (∑ u, gain D z u) ≤ 4*(n:ℤ)^2 := by
  have f := sum_global s b size
  have g := c.max_sum b s size
  have ht := c.height_bound size
  have h0 : 0 ≤ ∑ u, gain D z u := sum_nonneg fun u _ => gain_nonneg b s u
  have h1 : 0 ≤ (n:ℤ)-M := by omega
  have h2 : (100:ℤ) ≤ n := by omega
  have h3 : 0 ≤ ((n:ℤ)-M)^3 := by positivity
  have h4 : 3*(∑ u, gain D z u) + ((n:ℤ)-M)^3 ≤ 12*(n:ℤ)^2 := by
    nlinarith only [f,g,large,h2,mul_nonneg (sub_nonneg.mpr h2) (Int.natCast_nonneg n)]
  refine ⟨?_,by linarith⟩
  by_contra bad
  have t : (n:ℤ) < 10000*((n:ℤ)-M) := by omega
  have r := pow_le_pow_left₀ (Int.natCast_nonneg n) t.le 3
  have big : (13000000000000:ℤ) ≤ n := by omega
  have k := mul_le_mul_of_nonneg_right big (sq_nonneg (n:ℤ))
  have pos : 0 < (n:ℤ)^2 := by nlinarith
  nlinarith only [h0,h4,r,k,pos]

theorem exists_frame (s : Strong D) (b : Hub D z) :
    (∃ M p, Frame D z M p) ∨ (∃ M p, Frame (rev D) z M p) := by
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset V) (t D z)
    ⟨z,mem_univ _⟩
  have ce : ∀ v, t D z v ≤ t D z u := fun v => hu v (mem_univ v)
  rcases b.split s u with e | e
  · right
    refine ⟨t D z u,make_frame s.reverse (x:=u) (by simp [t,e]) ?_⟩
    intro v
    simpa [t,add_comm] using ce v
  · exact Or.inl ⟨_,make_frame s (x:=u) (by simp [t,e]) ce⟩

end
end Wiener

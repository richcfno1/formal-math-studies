import Parameters

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {e : ℝ}

def Positive (c : Label V) := ∀ v, c v ≠ 0

theorem plain {c : Label V} (h : Positive c) : Cover G c := by
  intro x y _
  have := h x
  have := h y
  omega

def atZero (G : SimpleGraph V) (x : V) : Label V := fun y =>
  if y=x then 0 else if G.Adj x y then 2 else 1

theorem zeroCover (G : SimpleGraph V) (x : V) : Cover G (atZero G x) := by
  intro u v a
  by_cases p : u=x
  · subst u
    simp [atZero,a,a.ne.symm]
  by_cases q : v=x
  · subst v
    simp [atZero,a.symm,a.ne]
  simp [atZero,p,q]
  split <;> split <;> decide

theorem notPositive (G : SimpleGraph V) (x : V) : ¬ Positive (atZero G x) :=
  fun h => h x (by simp [atZero])

variable [Fintype V]

theorem heavyCount (G : SimpleGraph V) (x : V) : mult (atZero G x) 2 = G.degree x := by
  rw [mult,← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_neighborFinset]
  by_cases t : y=x
  · subst y; simp [atZero]
  simp [atZero,t]

def rest (G : SimpleGraph V) := (valid G).filter (fun c => ¬ Positive c)

def extra (G : SimpleGraph V) (e : ℝ) := ∑ c ∈ rest G, weight e (1/2) c

theorem firstSplit (G : SimpleGraph V) (e : ℝ) :
    prob G e (1/2) =
      (∑ c ∈ Finset.univ.filter (Positive (V:=V)), weight e (1/2) c) + extra G e := by
  rw [validSplit _ _ _ Positive]
  have eq : (valid G).filter Positive = Finset.univ.filter Positive := by
    ext c
    simp [valid]
    exact fun h => plain h
  rw [eq]
  rfl

theorem upperTerm {d : ℕ} (q : ∀ v, d ≤ G.degree v) (h : Small (Fintype.card V) e)
    {c : Label V} (a : c ∈ rest G) : weight e (1/2) c ≤ e^d := by
  obtain ⟨b,m⟩ := Finset.mem_filter.mp a
  have u := (Finset.mem_filter.mp b).2
  unfold Positive at m
  push Not at m
  obtain ⟨v,z⟩ := m
  have l := (q v).trans (labels u z)
  have r : 0 ≤ 1-e-1/2 := by linarith [h.2.1]
  have t : 1-e-1/2 ≤ 1 := by linarith [h.1]
  unfold weight
  rw [mul_assoc]
  have w := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=mult c 1)
  have j := pow_le_one₀ r t (n:=mult c 0)
  exact (mul_le_of_le_one_right (pow_nonneg h.1.le _)
    ((mul_le_of_le_one_right (by positivity) j).trans w)).trans
    (pow_le_pow_of_le_one h.1.le h.upper l)

theorem lowerTerm (x : V) (h : Small (Fintype.card V) e) :
    e^(G.degree x) * (1/4:ℝ)^(Fintype.card V) ≤ weight e (1/2) (atZero G x) := by
  let c := atZero G x
  have b : mult c 1 + mult c 0 ≤ Fintype.card V := by have := counts c; omega
  have q : 1/4 ≤ 1-e-1/2 := by linarith [h.2.1]
  rw [weight,heavyCount,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.1.le _)
  have t : (0:ℝ) ≤ 1/4 := by norm_num
  refine (pow_le_pow_of_le_one t (by norm_num) b).trans ?_
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ t (by norm_num) _) (pow_le_pow_left₀ t q _)
    (by positivity) (by positivity)

theorem lowerExtra (x : V) (h : Small (Fintype.card V) e) :
    e^(G.degree x) * (1/4:ℝ)^(Fintype.card V) ≤ extra G e := by
  apply (lowerTerm x h).trans
  apply Finset.single_le_sum (f:=weight e (1/2)) (s:=rest G)
  · exact fun c _ => weightPos h.first.valid c
  simp [rest,valid,zeroCover,notPositive]

theorem loses (x : V) (q : ∀ v, H.degree x < G.degree v)
    (h : Small (Fintype.card V) e) : prob G e (1/2) < prob H e (1/2) := by
  rw [firstSplit,firstSplit]
  apply add_lt_add_right
  have z : 0 < e^(H.degree x) := pow_pos h.1 _
  have a : extra G e ≤ 3^(Fintype.card V)*e^(H.degree x + 1) :=
    unionBound (G:=G) (Finset.filter_subset _ _) (pow_nonneg h.1.le _)
      (fun _ t => upperTerm q h t)
  refine a.trans_lt (lt_of_lt_of_le ?_ (lowerExtra x h))
  rw [pow_succ]
  linarith [mul_lt_mul_of_pos_left h.2.2 z]

end
end FRel

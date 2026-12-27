import Arcs

noncomputable section
namespace Fusion
variable {ι : Type*}
variable (M : Mass ι) (G : Graph ι) (i j k : ι)

def below := G.w i k / M.m i - G.w j k / M.m j
def above := G.w k j / M.m j - G.w k i / M.m i

open Classical in
def term :=
  if k = i then G.w i j / M.m j
  else if k = j then G.w i j / M.m i
  else min (below M G i j k) (above M G i j k)

def contribution (q : Flow ι) (a b c : ι) :=
  (q a c - q c a) / M.m a - (q b c - q c b) / M.m b

theorem inner_bound {q : Flow ι} {x : ι → ℝ} (h : G.tight q x) (hij : x j < x i)
    (hi : k ≠ i) (hj : k ≠ j) :
    term M G i j k ≤ contribution M q i j k := by
  have hn (a b) : 0 ≤ q a b := h.1.1 a b
  have hu (a b) : q a b ≤ G.w a b := h.1.2 a b
  simp only [term,hi,hj,↓reduceIte,below,above,contribution]
  rcases lt_or_ge (x k) (x i) with hk|hk
  · refine (min_le_left _ _).trans ?_
    rw [(h.2 i k hk).1,(h.2 i k hk).2,sub_zero]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      ((sub_le_self _ (hn k j)).trans (hu j k)) (M.pos j).le) _
  have ht := hij.trans_le hk
  refine (min_le_right _ _).trans ?_
  rw [(h.2 k j ht).1,(h.2 k j ht).2,zero_sub,neg_div,sub_neg_eq_add,add_comm]
  have hb := div_le_div_of_nonneg_right (show -G.w k i ≤ q i k - q k i by
    linarith only [hn i k, hu k i]) (M.pos i).le
  rw [neg_div] at hb
  linarith only [hb]

theorem term_eq_left {q : Flow ι} {x : ι → ℝ} (h : G.tight q x) (hij : x j < x i) :
    term M G i j i = contribution M q i j i := by
  simp [term,contribution,neg_div,(h.2 i j hij).1,(h.2 i j hij).2]

theorem term_eq_right {q : Flow ι} {x : ι → ℝ} (h : G.tight q x) (hij : x j < x i) :
    term M G i j j = contribution M q i j j := by
  have hji : j ≠ i := fun e => hij.ne (congrArg x e)
  simp [term,hji,contribution,(h.2 i j hij).1,(h.2 i j hij).2]

variable [Fintype ι]

def margin := ∑ k, term M G i j k

theorem contribution_sum (q : Flow ι) :
    ∑ k, contribution M q i j k = divg q i / M.m i - divg q j / M.m j := by
  simp only [contribution,divg,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib]

theorem margin_bound {q : Flow ι} {x : ι → ℝ} (h : G.tight q x) (hij : x j < x i) :
    margin M G i j ≤ divg q i / M.m i - divg q j / M.m j := by
  rw [← contribution_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hi : k = i
  · subst k
    exact (term_eq_left M G i j h hij).le
  by_cases hj : k = j
  · subst k
    exact (term_eq_right M G i j h hij).le
  exact inner_bound M G i j k h hij hi hj

end Fusion

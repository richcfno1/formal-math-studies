import Cascade

noncomputable section
namespace Fusion
variable {ι : Type*}

structure Scale where
  t : ℝ
  pos : 0 ≤ t

instance : Zero Scale := ⟨⟨0,le_rfl⟩⟩
instance : One Scale := ⟨⟨1,zero_le_one⟩⟩

def scale (a : Scale) (G : Graph ι) : Graph ι :=
  ⟨fun i j => a.t * G.w i j,fun i j => mul_nonneg a.pos (G.pos i j)⟩

variable (G H : Graph ι) (a b : Scale)

theorem scale_zero : scale 0 G = 0 := graph_ext fun _ _ => zero_mul _
theorem scale_one : scale 1 G = G := graph_ext fun _ _ => one_mul _

theorem scaled_edge (i j : ι) : edge (scale a G) i j ↔ 0 < a.t ∧ edge G i j := by
  change (_ ∧ 0 < a.t * G.w i j + a.t * G.w j i) ↔ _
  rw [← mul_add]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨pos_of_mul_pos_left h (add_nonneg (G.pos _ _) (G.pos _ _)),
      hn,pos_of_mul_pos_right h a.pos⟩
  rintro ⟨ha,hn,h⟩
  exact ⟨hn,mul_pos ha h⟩

variable (M : Mass ι) (i j k : ι)

theorem scale_term : term M (scale a G) i j k = a.t * term M G i j k := by
  classical
  unfold term
  split
  · exact mul_div_assoc ..
  split
  · exact mul_div_assoc ..
  simp only [below,above,scale,mul_div_assoc,← mul_sub]
  rcases le_total (below M G i j k) (above M G i j k) with h|h
  · exact (min_eq_left (mul_le_mul_of_nonneg_left h a.pos)).trans
      (congrArg (a.t * ·) (min_eq_left h)).symm
  exact (min_eq_right (mul_le_mul_of_nonneg_left h a.pos)).trans
    (congrArg (a.t * ·) (min_eq_right h)).symm

theorem min_add (x y u v : ℝ) :
    min x y + min u v ≤ min (x+u) (y+v) :=
  le_min (add_le_add (min_le_left ..) (min_le_left ..))
         (add_le_add (min_le_right ..) (min_le_right ..))

theorem term_add : term M G i j k + term M H i j k ≤ term M (G+H) i j k := by
  classical
  have he (u v : ι) : (G+H).w u v = G.w u v + H.w u v := rfl
  unfold term
  split
  · rw [he,add_div]
  split
  · rw [he,add_div]
  have hb : below M (G+H) i j k = below M G i j k + below M H i j k := by
    simp only [below,he]; ring
  have hu : above M (G+H) i j k = above M G i j k + above M H i j k := by
    simp only [above,he]; ring
  rw [hb,hu]
  exact min_add ..

variable [Fintype ι]

theorem scale_margin : margin M (scale a G) i j = a.t * margin M G i j := by
  simp only [margin,scale_term,Finset.mul_sum]

theorem margin_add : margin M G i j + margin M H i j ≤ margin M (G+H) i j := by
  rw [margin,margin,margin,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => term_add G H M i j k

theorem scale_pair (ha : 0 < a.t) (hb : 0 < b.t) :
    exactPair M (scale a G) (scale b H) ↔ safe M G H := by
  rw [pair_iff]
  constructor
  · intro h u v e
    have hn := h u v ((scaled_edge G a u v).mpr ⟨ha,e⟩)
    rw [scale_margin] at hn
    exact nonneg_of_mul_nonneg_right hn hb
  intro h u v e
  rw [scale_margin]
  exact mul_nonneg hb.le (h u v ((scaled_edge G a u v).mp e).2)

theorem semigroup_iff (ha : 0 < a.t) (hb : 0 < b.t) :
    (∀ y, prox M (scale ⟨a.t+b.t,add_nonneg a.pos b.pos⟩ G) y =
      prox M (scale b G) (prox M (scale a G) y)) ↔ safe M G G := by
  rw [show scale ⟨a.t+b.t,add_nonneg a.pos b.pos⟩ G = scale a G + scale b G from
    graph_ext fun _ _ => add_mul ..]
  exact scale_pair G G a b M ha hb

end Fusion

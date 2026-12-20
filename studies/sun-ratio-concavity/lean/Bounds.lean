import Differences
import Seeds
namespace Sun
noncomputable section

def Box (u c : ℝ) := 0 ≤ u ∧ u ≤ c

theorem Box.mul {u v c d : ℝ} (hu : Box u c) (hv : Box v d) : Box (u*v) (c*d) :=
  ⟨mul_nonneg hu.1 hv.1,mul_le_mul hu.2 hv.2 hv.1 (hu.1.trans hu.2)⟩

theorem Box.add {u v c d : ℝ} (hu : Box u c) (hv : Box v d) : Box (u+v) (c+d) :=
  ⟨add_nonneg hu.1 hv.1, add_le_add hu.2 hv.2⟩

theorem Box.weaken {u c d : ℝ} (hu : Box u c) (h : c ≤ d) : Box u d :=
  ⟨hu.1,hu.2.trans h⟩

theorem y_box {x : ℝ} (hx : 1 ≤ x) : Box (Y x) (1/6) := by
  unfold Y
  refine ⟨one_div_nonneg.mpr (zpos hx).le,one_div_le_one_div_of_le (by norm_num) ?_⟩
  unfold Z; linarith

theorem b_box {y : ℝ} (hy : Box y (1/6)) : Box (B y) (1/6) ∧ Box (b y) (1/5) ∧ B y ≤ b y := by
  obtain ⟨h,h'⟩ := hy
  unfold B b Box
  have p := mul_nonneg h (sub_nonneg.mpr h')
  refine ⟨⟨by positivity,by nlinarith⟩,⟨by positivity,by nlinarith⟩,by nlinarith⟩

theorem cube_box {y : ℝ} (hy : Box y (1/6)) : Box (y^3) (1/200) := by
  rw [pow_succ,sq]
  exact ((hy.mul hy).mul hy).weaken (by norm_num)

theorem JL {y t : ℝ} (hy : Box y (1/6)) (ht : 2 ≤ t) :
    Box (J y t) (1/5) ∧ J y t ≤ b y ∧ Box (L y t) (1/200) := by
  obtain ⟨hb,hd,h⟩ := b_box hy
  have hp : 0 < t := by linarith
  have q : B y / t ≤ B y := div_le_self hb.1 (by linarith)
  have r : 0 ≤ B y/t := div_nonneg hb.1 hp.le
  have s : Box (1-2/t) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hp).mpr ht),sub_le_self _ (by positivity)⟩
  unfold J L
  exact ⟨⟨sub_nonneg.mpr (q.trans h),(sub_le_self _ r).trans hd.2⟩,sub_le_self _ r,
    ((cube_box hy).mul s).weaken (by norm_num)⟩

theorem forces {y u v : ℝ} (hy : Box y (1/6)) (hu : Box u (5/4)) (hv : Box v (5/4* (5/4))) :
    1 ≤ H y u v ∧ H y u v ≤ 38/25 := by
  have f := (b_box hy).1.mul hu
  have g := (cube_box hy).mul hv
  unfold H A
  constructor <;> linarith only [f.1,f.2,g.1,g.2,hy.1,hy.2]

theorem gains {t a : ℝ} (ht : 10 ≤ t) (ha : 4 ≤ a) (hb : a ≤ 5) :
    Box (gain t a) (5/4) ∧ Box (gain2 t a) 2 := by
  have pt : 0 < t := by linarith
  have pa : 0 < a-1 := by linarith
  have pb : 0 < a := by linarith
  unfold gain gain2
  refine ⟨⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩,
    ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩⟩
  calc
    _ ≤ (t+4)*(t+5) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith

theorem u_bound {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 10 ≤ n) : Box (U x n) (5/4) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨(upos hx n (by omega)).le,?_⟩
    by_cases hm : n ≤ 11
    · exact (Poly.start hx n hn hm).1
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have hk : (10:ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    have h1 := ih (k+1) (by omega) (by omega)
    have h0 := ih k (by omega) (by omega)
    have hy := y_box hx
    obtain ⟨hj,hjb,hl⟩ := JL hy (show (2:ℝ) ≤ k+3 by linarith)
    have v0 : 0 ≤ V x k := mul_nonneg h0.1 h1.1
    have a : A (Y x) / (k+3:ℝ) ≤ 3/26 := by
      rw [div_le_iff₀ (by positivity)]
      unfold A
      linarith only [hy.1,hk]
    have j : J (Y x) (k+3)*U x (k+1) ≤ b (Y x)*(5/4) :=
      mul_le_mul hjb h1.2 h1.1 (b_box hy).2.1.1
    have w : 4/5 ≤ F x (k+2) := by
      rw [normalized hx k]
      unfold b at j
      have q : (Y x)^2 ≤ 1/6*(1/6) := by rw [sq]; exact (hy.mul hy).2
      linarith only [mul_nonneg hl.1 v0,a,j,q,hy.2]
    linarith only [inverse hx (k+2) (by omega),
      mul_le_mul_of_nonneg_right w (upos hx (k+2) (by omega)).le]

end
end Sun

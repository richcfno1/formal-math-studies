import Rigidity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Attainment, exact equality and all-horizon bounds. -/

noncomputable section
namespace Tail
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r H : ℝ}

def pivot (i : I) (H : ℝ) (h : H ∈ Set.Icc (0:ℝ) 1) : Mask I where
  miss j := if j=i then H else 1
  lo j := by split; exact h.1; exact zero_le_one
  hi j := by split; exact h.2; exact le_rfl

def spread (i : I) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) : Mask I where
  miss j := if j=i then 1 else r
  lo j := by split; exact zero_le_one; exact hr.1
  hi j := by split; exact le_rfl; exact hr.2

theorem pivot_none (i : I) (h : H ∈ Set.Icc (0:ℝ) 1) :
    noneP (pivot i H h) = H := by simp [noneP,pivot]

theorem spread_none (i : I) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hn : Fintype.card I = n+1) : noneP (spread i r hr) = r^n := by
  rw [noneP,← prod_erase_mul _ _ (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, (spread i r hr).miss j = ∏ _j ∈ univ.erase i, r := by
    apply prod_congr rfl
    exact fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [he]
  simp [spread,card_erase_of_mem,hn]

omit [Fintype I] in
theorem singleton_score (i : I) : score {i} = share i := by
  ext S
  have he : ({i} : Finset I) ∪ S = insert i (S.erase i) := by ext; simp
  rw [score,share,he,card_insert_of_notMem (notMem_erase _ _)]
  simp

theorem pivot_reach (i : I) (h : H ∈ Set.Icc (0:ℝ) 1) (b : Mask I) :
    reach (pivot i H h) b = (1-H) * avg b (share i) := by
  rw [reach,avg,sum_eq_single {i}]
  · have he : weight (pivot i H h) {i} = 1-H := by
      rw [singleton_mass,prod_eq_one]
      · simp [pivot]
      · exact fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [he,response,singleton_score]
  · intro S _ hs
    by_cases hS : S = ∅
    · rw [hS,response_nil,mul_zero]
    have hh : ∃ j ∈ S, j ≠ i := by
      by_contra! hn
      obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp hS
      apply hs
      ext j
      rw [mem_singleton]
      exact ⟨hn j,fun h' => by rwa [h',← hn a ha]⟩
    obtain ⟨j,hj,hne⟩ := hh
    rw [weight,prod_eq_zero (mem_univ j) (by simp [hj,pivot,hne]),zero_mul]
  · simp

theorem attain (i : I) (h : H ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hn : Fintype.card I = n+1) :
    reach (pivot i H h) (spread i r hr) = (1-H) * flat n r := by
  rw [pivot_reach,integral_share,flat]
  congr 2
  ext t
  have he : ∏ j ∈ univ.erase i, ramp ((spread i r hr).miss j) t =
      ∏ _j ∈ univ.erase i, ramp r t := by
    apply prod_congr rfl
    intro j hj
    rw [show (spread i r hr).miss j = r from ite_eq_right (mem_erase.mp hj).1]
  rw [he,prod_const]
  simp [card_erase_of_mem,hn]

omit [Fintype I] [DecidableEq I] in
theorem mask_ext {f g : Mask I} (he : ∀ j, f.miss j = g.miss j) : f = g := by
  cases f; cases g
  congr 1
  exact funext he

theorem equality (h b : Mask I) (hn : Fintype.card I = n+1)
    (hp : 0 < n) (hr : 0 < r) (hr' : r < 1) (he : noneP b = r^n) (hh : noneP h < 1) :
    reach h b = (1-noneP h)*flat n r ↔
    ∃ i, h = pivot i (noneP h) (none_bounds h) ∧ b = spread i r ⟨hr.le,hr'.le⟩ := by
  constructor
  · intro hopt
    have hd : defect h b n r = 0 := sub_eq_zero.mpr hopt
    obtain ⟨i,hi⟩ : ∃ i, h.miss i < 1 := by
      by_contra! ha
      have : noneP h = 1 := prod_eq_one fun j _ => le_antisymm (h.hi j) (ha j)
      linarith
    have hb : 0 < noneP b := he.symm ▸ pow_pos hr _
    have hb' : noneP b < 1 := he.symm ▸ pow_lt_one₀ hr.le hr' hp.ne'
    have hj (j : I) (hne : j ≠ i) : h.miss j = 1 := by
      apply le_antisymm (h.hi j)
      by_contra! hj
      have hg := concentration h b (Ne.symm hne) hn hp hr hr'.le he
      rw [hd] at hg
      have hu := sub_pos.mpr hi
      have hv := sub_pos.mpr hj
      have hw := sub_pos.mpr hb'
      exact hg.not_gt (by positivity)
    have hi' : b.miss i = 1 := by
      apply le_antisymm (b.hi i)
      by_contra! hh'
      have hg := exclusion h b i hn hp hr hr'.le he
      rw [hd] at hg
      have hu := sub_pos.mpr hi
      have hv := sub_pos.mpr hh'
      exact hg.not_gt (by positivity)
    have hk (j k : I) (hji : j ≠ i) (hki : k ≠ i) : b.miss j = b.miss k := by
      by_contra hneq
      have hg := equalization h b i hji hki hn hp hr hr'.le he
      rw [hd] at hg
      have hu := sub_pos.mpr hi
      have hv := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)
      exact hg.not_gt (by positivity)
    refine ⟨i,mask_ext ?_,mask_ext ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        have hv : noneP h = h.miss i := by
          rw [noneP,← prod_erase_mul _ _ (mem_univ i),
            prod_eq_one (fun k hk => hj k (mem_erase.mp hk).1),one_mul]
        simp [pivot,hv]
      · simp [pivot,hji,hj j hji]
    · intro j
      by_cases hji : j = i
      · simp [spread,hji,hi']
      have hp' : b.miss j ^ n = r^n := by
        rw [← he,noneP,← prod_erase_mul _ _ (mem_univ i),hi',mul_one]
        have hc : (univ.erase i).card = n := by simp [card_erase_of_mem,hn]
        rw [← hc,← prod_const]
        apply prod_congr rfl
        exact fun k hk' => hk j k hji (mem_erase.mp hk').1
      rw [show (spread i r ⟨hr.le,hr'.le⟩).miss j = r from ite_eq_right hji]
      exact (pow_left_inj₀ (b.lo j) hr.le hp.ne').mp hp'
  · rintro ⟨i,he₁,he₂⟩
    exact (congrArg₂ reach he₁ he₂).trans (attain i _ _ hn)


open Real

theorem log_strict {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    2*(1-x) < (1+x)*(-log x) := by
  let f (t : ℝ) := (1+t)*log t - 2*t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f
      (1*log t+(1+t)*t⁻¹-2*1) t := by
    exact (((hasDerivAt_id' t).const_add 1).mul (hasDerivAt_log ht.ne')).sub
      ((hasDerivAt_id' t).const_mul 2)
  have hs : StrictMonoOn f (Set.Icc x 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht₀ := hx.trans ht.1
      have h := log_lt_sub_one_of_pos (inv_pos.mpr ht₀) (by simpa using ht.2.ne)
      rw [log_inv] at h
      rw [(hd t ht₀).deriv,add_mul,mul_inv_cancel₀ ht₀.ne']
      linarith
  have he := hs (Set.left_mem_Icc.mpr hx'.le) (Set.right_mem_Icc.mpr hx'.le) hx'
  simp only [f,log_one] at he
  linarith

theorem finite_rate (hp : 0 < n) (hr : 0 < r) (hr' : r < 1) :
    0 < (1+r^n)/2 - limit (r^n) ∧
    ((1+r^n)/2 - limit (r^n))/((n:ℝ)+1) ≤ flat n r - limit (r^n) := by
  have hb := pow_pos hr n
  have hb' := pow_lt_one₀ hr.le hr' hp.ne'
  have hn : 0 < (n:ℝ) := by positivity
  have hz := neg_pos.mpr (log_neg hb hb')
  constructor
  · rw [sub_pos,limit,div_lt_iff₀ hz]
    linarith only [log_strict hb hb']
  · have hs : 2 * (1-r) * limit (r^n) * (n:ℝ) ≤ (1-r^n)*(1+r) := by
      rw [limit,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hz,log_pow]
      linarith only [mul_le_mul_of_nonneg_right (log_strict hr hr').le
        (mul_nonneg (sub_nonneg.mpr hb'.le) hn.le)]
    rw [flat_formula n hr',pow_succ]
    have h' := sub_pos.mpr hr'
    field_simp
    linarith only [hs]

theorem horizon_lower (h b : Mask I)
    (hn : Fintype.card I = n+1) (hp : 0 < n)
    (h0 : 0 < noneP b) (h1 : noneP b < 1) :
    (1-noneP h) * (limit (noneP b) +
      ((1+noneP b)/2 - limit (noneP b))/((n:ℝ)+1)) ≤ reach h b := by
  obtain ⟨r,hr,hr',he⟩ := finite_root h0 h1.le hp
  have ht : r < 1 := hr'.lt_of_ne (by intro e; simp [e] at he; linarith)
  apply le_trans _ (finite_bound h b hn hp hr hr' he)
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (none_bounds h).2)
  linarith only [(finite_rate hp hr ht).2]

theorem all_horizons {B : ℝ} (hH : H ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 < B) (hb' : B < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ h b : Mask (Fin (n+1)), noneP h = H ∧ noneP b = B ∧
      reach h b < (1-H) * limit B + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have h0 := (one_div_pos.mpr hε).trans hn
  have hp : 0 < n := by exact_mod_cast h0
  obtain ⟨r,hr,hr',he⟩ := finite_root hb hb'.le hp
  have ht : r < 1 := hr'.lt_of_ne (by intro e; simp [e] at he; linarith)
  let i : Fin (n+1) := 0
  have hcard := Fintype.card_fin (n+1)
  refine ⟨n,hp,pivot i H hH,spread i r ⟨hr.le,hr'⟩,pivot_none i hH,
    (spread_none i _ hcard).trans he.symm,?_⟩
  rw [attain i _ _ hcard,he]
  have heps : 1/((n:ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hn]
  linarith only [mul_le_mul_of_nonneg_left (limit_bounds hp hr ht).2
    (sub_nonneg.mpr hH.2),heps,mul_nonneg hH.1 (show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity)]


/-! ## Several reward cuts above one acceptance threshold -/

variable {J : Type} {q : ℝ} {u : J → ℝ}

def Below (a b : Mask I) := ∀ i, a.miss i ≤ b.miss i

structure Market (I J : Type) [Fintype I] (q : ℝ) (u : J → ℝ) where
  start : Mask I
  band : J → Mask I
  initial : noneP start = q
  levels : ∀ j, noneP (band j) = u j
  includes : ∀ j, Below start (band j)
  ordered : ∀ j k, u j < u k → Below (band j) (band k)
  ties : ∀ j k, u j = u k → band j = band k

omit [DecidableEq I] in
theorem miss_pos (f : Mask I) (hf : 0 < noneP f) (i : I) : 0 < f.miss i := by
  classical
  by_contra! h
  exact hf.ne' (prod_eq_zero (mem_univ i) (le_antisymm h (f.lo i)))

def ratio (f g : Mask I) : Mask I where
  miss i := min 1 (f.miss i/g.miss i)
  lo i := le_min zero_le_one (div_nonneg (f.lo i) (g.lo i))
  hi _ := min_le_left _ _

omit [DecidableEq I] in
theorem ratio_eq {f g : Mask I} (h : Below f g) (hp : 0 < noneP g) (i : I) :
    (ratio f g).miss i = f.miss i/g.miss i :=
  min_eq_right ((div_le_one (miss_pos g hp i)).mpr (h i))

omit [DecidableEq I] in
theorem ratio_join {f g : Mask I} (h : Below f g) (hp : 0 < noneP g) :
    join g (ratio f g) = f := by
  apply mask_ext
  intro i
  change g.miss i * _ = _
  rw [ratio_eq h hp,mul_div_cancel₀ _ (miss_pos g hp i).ne']

omit [DecidableEq I] in
theorem none_ratio {f g : Mask I} (h : Below f g) (hp : 0 < noneP g) :
    noneP (ratio f g) = noneP f / noneP g := by
  rw [eq_div_iff hp.ne',mul_comm,← none_join,ratio_join h hp]

omit [DecidableEq I] in
theorem ratio_chain {f g h : Mask I} (a : Below f g) (b : Below g h) (c : Below f h)
    (hp : 0 < noneP g) (hq : 0 < noneP h) :
    join (ratio g h) (ratio f g) = ratio f h := by
  apply mask_ext
  intro i
  simp only [join,ratio_eq a hp,ratio_eq b hq,ratio_eq c hq]
  have := miss_pos g hp i
  have := miss_pos h hq i
  field_simp

def chance (M : Market I J q u) (j : J) :=
  reach (M.band j) (ratio M.start (M.band j))

def key (q u : ℝ) := (1-u) * limit (q/u)

def cost (q u v : ℝ) :=
  if u < v then (1-v)*((1-u/v)*surcharge 1 1 (q/u) (u/v)) else 0

def gap (M : Market I J q u) (j : J) := chance M j - key q (u j)

variable (M : Market I J q u)

theorem nonnegative (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hq : 0 < q) (hu : ∀ j, q < u j) (j : J) :
    0 ≤ gap M j := by
  have hv : 0 < noneP (M.band j) := (hq.trans (hu j)).trans_eq (M.levels j).symm
  have he := none_ratio (M.includes j) hv
  rw [M.initial,M.levels] at he
  have h := kernel_bound (M.band j) (ratio M.start (M.band j)) hn hp
    (he.symm ▸ div_pos hq (hq.trans (hu j))) (he.symm ▸ (div_lt_one (hq.trans (hu j))).mpr (hu j))
  rw [M.levels,he] at h
  exact sub_nonneg.mpr h

theorem pair_gap (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hq : 0 < q) (hu : ∀ j, q < u j) (j k : J) :
    cost q (u j) (u k) ≤ gap M j + gap M k := by
  unfold cost
  split
  · rename_i hjk
    have hv (l : J) : 0 < noneP (M.band l) :=
      (hq.trans (hu l)).trans_eq (M.levels l).symm
    have h₁ := M.includes j
    have h₂ := M.ordered j k hjk
    have he₁ := none_ratio h₁ (hv j)
    have he₂ := none_ratio h₂ (hv k)
    have he₃ := none_ratio (M.includes k) (hv k)
    rw [M.levels,M.levels] at he₂
    rw [M.initial,M.levels] at he₁ he₃
    have h := coupled_limit (M.band k) (ratio (M.band j) (M.band k))
      (ratio M.start (M.band j)) hn hp (he₁.symm ▸ div_pos hq (hq.trans (hu j)))
      (he₁.symm ▸ (div_lt_one (hq.trans (hu j))).mpr (hu j))
      (he₂.symm ▸ div_pos (hq.trans (hu j)) (hq.trans (hu k))) zero_le_one zero_le_one
    rw [ratio_join h₂ (hv k),ratio_chain h₁ h₂ (M.includes k) (hv j) (hv k),
      he₁,he₂,he₃,M.levels,M.levels] at h
    unfold gap chance key
    linarith only [h]
  · exact add_nonneg (nonnegative M hn hp hq hu j) (nonnegative M hn hp hq hu k)


variable [Fintype J] (w : J → ℝ)

def correction (q : ℝ) (u w : J → ℝ) :=
  ∑ j, ∑ k, w j * w k * cost q (u j) (u k)

def excess (M : Market I J q u) (w : J → ℝ) := ∑ j, w j * gap M j

theorem aggregate (hn : Fintype.card I = n+1) (hp : 0 < n)
    (hq : 0 < q) (hu : ∀ j, q < u j) (hw : ∀ j, 0 ≤ w j) :
    correction q u w ≤ 2 * (∑ j, w j) * excess M w := by
  have he (j : J) : (∑ k, w j * w k * (gap M j + gap M k)) =
      (w j * gap M j)*(∑ k, w k) + w j * excess M w := by
    rw [excess,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    ring
  apply le_trans (b := ∑ j, ∑ k, w j * w k * (gap M j + gap M k))
  · exact sum_le_sum (fun j _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (pair_gap M hn hp hq hu j k) (mul_nonneg (hw j) (hw k)))
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,← sum_mul,excess]
  exact le_of_eq (by ring)

theorem correction_positive (hq : 0 < q) (hu : ∀ j, q < u j)
    (h1 : ∀ j, u j < 1) (hw : ∀ j, 0 < w j) {j k : J} (h : u j < u k) :
    0 < correction q u w := by
  have hp (a b : J) (h : u a < u b) : 0 < cost q (u a) (u b) := by
    have ha := hq.trans (hu a)
    have hb := hq.trans (hu b)
    have hz := sub_pos.mpr ((div_lt_one ha).mpr (hu a))
    rw [cost,ite_eq_left h,surcharge]
    exact mul_pos (sub_pos.mpr (h1 b)) (mul_pos (sub_pos.mpr ((div_lt_one hb).mpr h))
      (lt_min (by positivity) (by positivity)))
  have hn (a b : J) : 0 ≤ w a * w b * cost q (u a) (u b) := by
    apply mul_nonneg (mul_pos (hw _) (hw _)).le
    by_cases he : u a < u b
    · exact (hp a b he).le
    · simp [cost,he]
  exact sum_pos' (fun a _ => sum_nonneg (fun b _ => hn a b)) ⟨j,mem_univ _,
    sum_pos' (fun b _ => hn j b) ⟨k,mem_univ _,mul_pos (mul_pos (hw _) (hw _)) (hp j k h)⟩⟩

def Approachable (q : ℝ) (u w : J → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ D : Market (Fin (n+2)) J q u, excess D w < ε

theorem sharp_profile [Nonempty J] (hq : 0 < q) (hu : ∀ j, q < u j)
    (h1 : ∀ j, u j < 1) (hw : ∀ j, 0 < w j) :
    Approachable q u w ↔ ∀ j k, u j = u k := by
  have hw' : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  constructor
  · intro ha j k
    have contra (a b : J) (h : u a < u b) : False := by
      have hpos := correction_positive w hq hu h1 hw h
      have hv : 0 < 2 * (∑ j, w j) := by positivity
      obtain ⟨m,D,he⟩ := ha _ (div_pos hpos hv)
      have hh := aggregate D w (Fintype.card_fin _) (Nat.succ_pos m) hq hu (fun j => (hw j).le)
      exact hh.not_gt (by rw [mul_comm];exact (lt_div_iff₀ hv).mp he)
    exact le_antisymm (le_of_not_gt (contra k j)) (le_of_not_gt (contra j k))
  · intro hc ε hε
    let a := Classical.arbitrary J
    have hu' := hq.trans (hu a)
    obtain ⟨n,hp,h,b,hh,hb,he⟩ := all_horizons ⟨hu'.le,(h1 a).le⟩
      (div_pos hq hu') ((div_lt_one hu').mpr (hu a)) _ (div_pos hε hw')
    cases n with
    | zero => omega
    | succ m =>
      have hsub : Below (join h b) h :=
        fun i => mul_le_of_le_one_right (h.lo i) (b.hi i)
      let D : Market (Fin (m+2)) J q u := {
        start := join h b
        band := fun _ => h
        initial := by rw [none_join,hh,hb,mul_div_cancel₀ _ hu'.ne']
        levels := fun j => hh.trans (hc a j)
        includes := fun _ => hsub
        ordered := fun _ _ _ _ => le_rfl
        ties := fun _ _ _ => rfl
      }
      have hr : ratio (join h b) h = b := by
        apply mask_ext
        intro i
        have hh' : 0 < noneP h := hh.symm ▸ hu'
        rw [ratio_eq hsub hh']
        exact mul_div_cancel_left₀ _ (miss_pos h hh' i).ne'
      refine ⟨m,D,?_⟩
      have hg (j : J) : gap D j = reach h b - (1-u a)*limit (q/u a) := by
        simp only [gap,chance,D,hr,key,hc j a]
      rw [excess]
      simp_rw [hg]
      rw [← sum_mul]
      rw [mul_comm,← lt_div_iff₀ hw']
      linarith only [he]

end Tail

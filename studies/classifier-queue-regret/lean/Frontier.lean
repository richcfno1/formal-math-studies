import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A two-scenario allocation problem with oppositely ordered charges. -/
noncomputable section
open Finset
open scoped Classical
namespace Queue
variable {I : Type} [Fintype I] [DecidableEq I] {p q : I → ℝ} {S T : Finset I}

abbrev Risk := ℝ × ℝ

def worst (r : Risk) := max r.1 r.2

def mix (a : ℝ) (r s : Risk) : Risk :=
  ((1-a)*r.1+a*s.1,(1-a)*r.2+a*s.2)

inductive Lottery (F : Risk → Prop) : Risk → Prop where
  | pure {r} : F r → Lottery F r
  | blend {r s} (a : ℝ) : 0 ≤ a → a ≤ 1 → Lottery F r → Lottery F s →
      Lottery F (mix a r s)

def Exact (F : Risk → Prop) (v : ℝ) :=
  (∀ r, F r → v ≤ worst r) ∧ ∃ r, F r ∧ worst r = v

def bill (p q : I → ℝ) (S : Finset I) : Risk :=
  (∑ i ∈ S, p i, ∑ i ∈ Sᶜ, q i)

def Cut (p : I → ℝ) (S : Finset I) := ∀ i ∈ S, ∀ j ∉ S, p i ≤ p j

structure Opposed (p q : I → ℝ) : Prop where
  lo : ∀ i, 0 ≤ p i
  hi : ∀ i, 0 ≤ q i
  anti : ∀ i j, p i ≤ p j → q j ≤ q i

structure Model (p q : I → ℝ) (F : Risk → Prop) : Prop where
  costs : Opposed p q
  lower : ∀ r, F r → ∃ S, (bill p q S).1 ≤ r.1 ∧ (bill p q S).2 ≤ r.2
  upper : ∀ S, Cut p S → F (bill p q S)

structure Pivot (p q : I → ℝ) (S : Finset I) (i : I) : Prop where
  fresh : i ∉ S
  before : ∀ j ∈ S, p j ≤ p i
  after : ∀ j ∉ S, p i ≤ p j
  below : (bill p q S).1 ≤ (bill p q S).2
  above : (bill p q (insert i S)).2 ≤ (bill p q (insert i S)).1

variable {i : I}

theorem Pivot.left (h : Pivot p q S i) : Cut p S :=
  fun a ha b hb => (h.before a ha).trans (h.after b hb)

theorem Pivot.right (h : Pivot p q S i) : Cut p (insert i S) := by
  intro a ha b hb
  have h₀ := h.after b (fun h => hb (mem_insert_of_mem h))
  rcases mem_insert.mp ha with rfl | ha
  · exact h₀
  exact (h.before _ ha).trans h₀

theorem has_pivot (hp : Opposed p q) :
    (∑ j, p j) = 0 ∨ ∃ S i, Pivot p q S i := by
  let U : Finset (Finset I) := univ.filter fun S =>
    Cut p S ∧ (bill p q S).1 ≤ (bill p q S).2
  have h₀ : (∅ : Finset I) ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,by simp [Cut],?_⟩
    simp only [bill,sum_empty]
    exact sum_nonneg fun j _ => hp.hi j
  obtain ⟨S,hS,hmax⟩ := exists_max_image U card ⟨∅,h₀⟩
  obtain ⟨hc,hb⟩ := (mem_filter.mp hS).2
  by_cases hs : S = univ
  · subst S
    left
    simp [bill] at hb
    exact le_antisymm hb (sum_nonneg fun j _ => hp.lo j)
  right
  have hne : Sᶜ.Nonempty := by
    by_contra! h
    simp_all
  obtain ⟨i,hi,hmin⟩ := exists_min_image Sᶜ p hne
  have hi' := mem_compl.mp hi
  refine ⟨S,i,hi',fun j hj => hc j hj i hi',fun j hj => hmin j (mem_compl.mpr hj),hb,?_⟩
  by_contra! h
  have hn : insert i S ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_,h.le⟩
    intro j hj k hk
    have hk' := show k ∉ S from fun h => hk (mem_insert_of_mem h)
    rcases mem_insert.mp hj with rfl | hj
    · exact hmin _ (mem_compl.mpr hk')
    exact hc _ hj _ hk'
  have hh := hmax _ hn
  rw [card_insert_of_notMem hi'] at hh
  omega

omit [Fintype I] in
theorem sum_small (p : I → ℝ) (a : ℝ) (ha : 0 ≤ a) (hc : S.card ≤ T.card)
    (hl : ∀ i ∈ S, p i ≤ a) (hr : ∀ j ∉ S, a ≤ p j) :
    ∑ i ∈ S, p i ≤ ∑ i ∈ T, p i := by
  have hle : (S \ T).card ≤ (T \ S).card := by
    rw [card_sdiff,card_sdiff,inter_comm S T]
    omega
  have h₁ := sum_le_card_nsmul (S \ T) p a (fun i hi => hl i (mem_sdiff.mp hi).1)
  have h₂ := card_nsmul_le_sum (T \ S) p a (fun i hi => hr i (mem_sdiff.mp hi).2)
  have h₃ : (S \ T).card • a ≤ (T \ S).card • a := by
    simp only [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) ha
  have h₄ := sum_sdiff (f:=p) (inter_subset_left (s₁:=S) (s₂:=T))
  have h₅ := sum_sdiff (f:=p) (inter_subset_right (s₁:=S) (s₂:=T))
  rw [sdiff_inter_self_left] at h₄
  rw [sdiff_inter_self_right] at h₅
  exact (h₄.symm.le.trans ((add_le_add_left (h₁.trans (h₃.trans h₂)) _).trans h₅.le))

variable {F : Risk → Prop}

theorem deterministic (hm : Model p q F) (hp : Pivot p q S i) :
    Exact F (min (bill p q S).2 (bill p q (insert i S)).1) := by
  constructor
  · intro r hr
    obtain ⟨T,ha,hb⟩ := hm.lower _ hr
    rcases le_or_gt T.card S.card with hc | hc
    · refine (min_le_left _ _).trans ((le_trans ?_ hb).trans (le_max_right _ _))
      apply sum_small q (q i) (hm.costs.hi i)
      · rw [card_compl,card_compl]
        omega
      · exact fun j hj => hm.costs.anti _ _ (hp.after j (mem_compl.mp hj))
      · exact fun j hj => hm.costs.anti _ _ (hp.before j (notMem_compl.mp hj))
    · refine (min_le_right _ _).trans ((le_trans ?_ ha).trans (le_max_left _ _))
      apply sum_small p (p i) (hm.costs.lo i)
      · rwa [card_insert_of_notMem hp.fresh]
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact le_rfl
        exact hp.before j hj
      · exact fun j hj => hp.after j (fun h => hj (mem_insert_of_mem h))
  · rcases le_total (bill p q S).2 (bill p q (insert i S)).1 with h | h
    · exact ⟨_,hm.upper _ hp.left,by rw [worst,max_eq_right hp.below,min_eq_left h]⟩
    exact ⟨_,hm.upper _ hp.right,by rw [worst,max_eq_left hp.above,min_eq_right h]⟩

def price (P Q : ℝ) (r : Risk) := Q*r.1 + P*r.2

theorem pivot_change (hp : Pivot p q S i) :
    (bill p q (insert i S)).1 = (bill p q S).1 + p i ∧
    (bill p q (insert i S)).2 = (bill p q S).2 - q i := by
  have h₁ := sum_add_sum_compl S q
  have h₂ := sum_add_sum_compl (insert i S) q
  rw [sum_insert hp.fresh] at h₂
  simp only [bill,sum_insert hp.fresh]
  constructor <;> linarith

theorem pivot_floor (hm : Model p q F) (hp : Pivot p q S i)
    {r : Risk} (hr : Lottery F r) :
    price (p i) (q i) (bill p q S) ≤ price (p i) (q i) r := by
  induction hr with
  | blend a ha ha' _ _ h₁ h₂ =>
    unfold price at *
    simp only [mix]
    linear_combination (1-a) * h₁ + a * h₂
  | @pure r hr =>
    obtain ⟨T,ha,hb⟩ := hm.lower r hr
    have h₀ := add_le_add (mul_le_mul_of_nonneg_left ha (hm.costs.hi i))
      (mul_le_mul_of_nonneg_left hb (hm.costs.lo i))
    refine le_trans ?_ h₀
    have hv (U : Finset I) : price (p i) (q i) (bill p q U) =
        ∑ j, if j ∈ U then q i * p j else p i * q j := by
      simp only [price,bill,mul_sum,sum_ite,filter_mem_eq_inter,univ_inter]
      rw [show univ.filter (fun x => x ∉ U) = Uᶜ by ext; simp]
    change _ ≤ price (p i) (q i) (bill p q T)
    rw [hv,hv]
    refine sum_le_sum fun j _ => ?_
    split_ifs with hj _ _ <;> try exact le_rfl
    · rw [mul_comm (q i)]
      exact mul_le_mul (hp.before _ hj) (hm.costs.anti _ _ (hp.before _ hj))
        (hm.costs.hi _) (hm.costs.lo _)
    rw [mul_comm (q i)]
    exact mul_le_mul (hp.after _ hj) (hm.costs.anti _ _ (hp.after _ hj))
      (hm.costs.hi _) (hm.costs.lo _)

def randomizedValue (p q : I → ℝ) (S : Finset I) (i : I) :=
  price (p i) (q i) (bill p q S) / (p i + q i)

theorem randomized (hm : Model p q F) (hp : Pivot p q S i) (hi : 0 < p i + q i) :
    Exact (Lottery F) (randomizedValue p q S i) := by
  constructor
  · intro r hr
    apply (div_le_iff₀ hi).mpr
    refine (pivot_floor hm hp hr).trans ?_
    unfold price
    have h₁ := mul_le_mul_of_nonneg_left (show r.1 ≤ worst r from le_max_left _ _) (hm.costs.hi i)
    have h₂ := mul_le_mul_of_nonneg_left (show r.2 ≤ worst r from le_max_right _ _) (hm.costs.lo i)
    linarith
  · let a := ((bill p q S).2 - (bill p q S).1) / (p i + q i)
    obtain ⟨h₁,h₂⟩ := pivot_change hp
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hp.below) hi.le
    have hu : a ≤ 1 := (div_le_iff₀ hi).mpr (by linarith [hp.above])
    refine ⟨_,.blend a ha hu (.pure (hm.upper _ hp.left)) (.pure (hm.upper _ hp.right)),?_⟩
    simp only [worst,mix,h₁,h₂,a,randomizedValue,price]
    have he : (1 - ((bill p q S).2 - (bill p q S).1) / (p i + q i)) * (bill p q S).1 +
        ((bill p q S).2 - (bill p q S).1) / (p i + q i) * ((bill p q S).1 + p i) =
        (q i * (bill p q S).1 + p i * (bill p q S).2) / (p i + q i) := by
      field_simp
      ring
    rw [he]
    apply max_eq_left
    apply le_of_eq
    field_simp
    ring

theorem zero_case (hm : Model p q F) (h : (∑ j, p j) = 0) :
    Exact F 0 ∧ Exact (Lottery F) 0 := by
  have ht := hm.upper univ (by simp [Cut])
  have hw : worst (bill p q univ) = 0 := by simp [worst,bill,h]
  have hn (r : Risk) (hr : Lottery F r) : 0 ≤ r.1 := by
    induction hr with
    | pure h =>
      obtain ⟨S,hS,_⟩ := hm.lower _ h
      exact (sum_nonneg fun j _ => hm.costs.lo j).trans hS
    | blend a ha hu _ _ h₁ h₂ =>
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) h₁) (mul_nonneg ha h₂)
  exact ⟨⟨fun r hr => (hn r (.pure hr)).trans (le_max_left _ _),_,ht,hw⟩,
    fun r hr => (hn r hr).trans (le_max_left _ _),_,.pure ht,hw⟩

/-- Upper closure permits discarding dominated choices. -/
def Up (F : Risk → Prop) (s : Risk) := ∃ r, F r ∧ r.1 ≤ s.1 ∧ r.2 ≤ s.2

theorem strip {v : ℝ} (h : Exact (Up F) v) : Exact F v := by
  have h₀ (r : Risk) (hr : F r) := h.1 r ⟨r,hr,le_rfl,le_rfl⟩
  obtain ⟨s,⟨r,hr,h₁,h₂⟩,hs⟩ := h.2
  exact ⟨h₀,r,hr,le_antisymm ((max_le_max h₁ h₂).trans hs.le) (h₀ r hr)⟩

theorem strip_lottery {v : ℝ} (h : Exact (Lottery (Up F)) v) : Exact (Lottery F) v := by
  have h₀ (r : Risk) (hr : Lottery F r) : v ≤ worst r := by
    apply h.1
    induction hr with
    | pure h => exact .pure ⟨_,h,le_rfl,le_rfl⟩
    | blend a ha hu _ _ h₁ h₂ => exact .blend a ha hu h₁ h₂
  have improve (s : Risk) (hs : Lottery (Up F) s) : Up (Lottery F) s := by
    induction hs with
    | pure h =>
      obtain ⟨r,hr,h₁,h₂⟩ := h
      exact ⟨r,.pure hr,h₁,h₂⟩
    | blend a ha hu _ _ h₁ h₂ =>
      obtain ⟨r,hr,hr₁,hr₂⟩ := h₁
      obtain ⟨s,hs,hs₁,hs₂⟩ := h₂
      exact ⟨_,.blend a ha hu hr hs,
        add_le_add (mul_le_mul_of_nonneg_left hr₁ (sub_nonneg.mpr hu))
          (mul_le_mul_of_nonneg_left hs₁ ha),
        add_le_add (mul_le_mul_of_nonneg_left hr₂ (sub_nonneg.mpr hu))
          (mul_le_mul_of_nonneg_left hs₂ ha)⟩
  obtain ⟨s,hs,hv⟩ := h.2
  obtain ⟨r,hr,h₁,h₂⟩ := improve s hs
  exact ⟨h₀,r,hr,le_antisymm ((max_le_max h₁ h₂).trans hv.le) (h₀ _ hr)⟩

end Queue

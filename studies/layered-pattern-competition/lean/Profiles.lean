import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Finite Price polynomials and existence at a fixed layer budget. -/
noncomputable section
namespace Layer

def sq : List ℝ → ℝ
  | [] => 0
  | x :: l => x^2 + sq l

def value (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: l => value t l + x * sq l + t * x^2 * l.sum

def Good (l : List ℝ) := ∀ a ∈ l, 0 < a

def Feasible (l : List ℝ) := Good l ∧ l.sum = 1

theorem mass_nn {l : List ℝ} (hl : Good l) : 0 ≤ l.sum :=
  List.sum_nonneg (fun a h => (hl a h).le)

theorem sq_append (l r : List ℝ) : sq (l ++ r) = sq l + sq r := by
  induction l with
  | nil => simp [sq]
  | cons a l ih => simp [sq,ih,add_assoc]

theorem value_append (t : ℝ) (l r : List ℝ) :
    value t (l ++ r) = value t l + value t r + l.sum * sq r + t * sq l * r.sum := by
  induction l with
  | nil => simp [value,sq]
  | cons a l ih =>
    simp only [List.cons_append,value,sq,ih,List.sum_append,List.sum_cons,sq_append]
    ring

def profiles (t : ℝ) (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ l : List ℝ, (∀ a ∈ l, a ∈ Set.Icc (0:ℝ) 1) ∧ l.length = n ∧
    (l.sum,sq l,value t l) = z}

def grow (t : ℝ) (y : ℝ × ℝ × ℝ × ℝ) :=
  (y.1 + y.2.1, y.1^2 + y.2.2.1, y.2.2.2 + y.1 * y.2.2.1 + t * y.1^2 * y.2.1)

theorem profiles_compact (t : ℝ) (n : ℕ) : IsCompact (profiles t n) := by
  induction n with
  | zero =>
    have he : profiles t 0 = {(0,0,0)} := by
      ext z
      simp [profiles,sq,value,eq_comm]
    rw [he]
    exact isCompact_singleton
  | succ n ih =>
    have he : profiles t (n+1) =
        grow t '' (Set.Icc (0:ℝ) 1 ×ˢ profiles t n) := by
      ext z
      constructor
      · rintro ⟨l,hl,hn,rfl⟩
        cases l with
        | nil => simp at hn
        | cons a l =>
          obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hl
          exact ⟨(a,l.sum,sq l,value t l),⟨ha,l,hl,Nat.succ.inj hn,rfl⟩,by
            simp [grow,sq,value]⟩
      · rintro ⟨⟨a,z⟩,⟨ha,l,hl,hn,he⟩,rfl⟩
        change (l.sum,sq l,value t l) = z at he
        subst z
        exact ⟨a :: l,List.forall_mem_cons.mpr ⟨ha,hl⟩,by simp [hn],by simp [grow,sq,value]⟩
    rw [he]
    apply (isCompact_Icc.prod ih).image
    unfold grow
    fun_prop

theorem prune (t : ℝ) (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) :
    ∃ k, Good k ∧ k.length ≤ l.length ∧ k.sum = l.sum ∧ sq k = sq l ∧ value t k = value t l := by
  induction l with
  | nil => exact ⟨[],by simp [Good],le_rfl,rfl,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨k,hk,hn,hm,hs,hv⟩ := ih hl
    rcases ha.eq_or_lt with rfl|hp
    · exact ⟨k,hk,le_trans hn (by simp),by simp [hm],by simp [sq,hs],by simp [value,hv]⟩
    · exact ⟨a::k,List.forall_mem_cons.mpr ⟨hp,hk⟩,Nat.succ_le_succ hn,by simp [hm],
        by simp [sq,hs],by simp [value,hv,hs,hm]⟩

theorem embed_profile (t : ℝ) {l : List ℝ} (hl : Feasible l) {n : ℕ} (hn : l.length ≤ n) :
    (l.sum,sq l,value t l) ∈ profiles t n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨l,?_,rfl,rfl⟩
    intro a ha
    refine ⟨(hl.1 a ha).le,?_⟩
    rw [← hl.2]
    exact List.single_le_sum (fun x h => (hl.1 x h).le) a ha
  | succ n _ ih =>
    obtain ⟨k,hk,hn,he⟩ := ih
    exact ⟨0::k,List.forall_mem_cons.mpr ⟨by simp,hk⟩,by simp [hn],by
      simpa [sq,value] using he⟩

structure Best (t : ℝ) (n : ℕ) (l : List ℝ) : Prop where
  legal : Feasible l
  size : l.length ≤ n
  best : ∀ k, Feasible k → k.length ≤ n → value t k ≤ value t l
  short : ∀ k, Feasible k → k.length < l.length → value t k < value t l

theorem best_exists (t : ℝ) {n : ℕ} (hn : 1 ≤ n) : ∃ l, Best t n l := by
  classical
  let S := profiles t n ∩ {z : ℝ × ℝ × ℝ | z.1 = 1}
  have hc : IsCompact S := (profiles_compact t n).inter_right
    (isClosed_eq continuous_fst continuous_const)
  have he : S.Nonempty :=
    ⟨_,embed_profile t (l := [1]) (by simp [Feasible,Good]) hn,by simp⟩
  obtain ⟨z,⟨⟨l,hl,hln,hlz⟩,hz⟩,hmax⟩ :=
    hc.exists_isMaxOn he (f := fun z => z.2.2) continuous_snd.snd.continuousOn
  subst z
  obtain ⟨k,hk,hkn,hkm,_,hkv⟩ := prune t l (fun a ha => (hl a ha).1)
  have h : ∃ m, ∃ v, Feasible v ∧ v.length = m ∧ m ≤ n ∧ value t l ≤ value t v :=
    ⟨_,k,⟨hk,hkm.trans hz⟩,rfl,hkn.trans_eq hln,hkv.ge⟩
  obtain ⟨v,hv,hvm,hm,hval⟩ := Nat.find_spec h
  refine ⟨v,hv,hvm.le.trans hm,?_,?_⟩
  · intro u hu hul
    exact le_trans (hmax (show (u.sum,sq u,value t u) ∈ S from
      ⟨embed_profile t hu hul,hu.2⟩)) hval
  · intro u hu hul
    by_contra! hu'
    have hmin := Nat.find_min' h (show ∃ w, Feasible w ∧ w.length = u.length ∧
        u.length ≤ n ∧ value t l ≤ value t w from
      ⟨u,hu,rfl,hul.le.trans (hvm.le.trans hm),hval.trans hu'⟩)
    exact hul.not_ge (hvm.le.trans hmin)
end Layer

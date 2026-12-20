import Target

/-! Stockmeyer, JIS 26 (2023), Article 23.5.2. Propositions 1 and 7
and Definition 5 in zero-based list notation. -/
namespace Score
open List
open scoped Classical
noncomputable section

def Scores (strict : Prop) (n : ℕ) (s : List ℕ) : Prop :=
  s.length = n ∧ s.Pairwise (· ≤ ·) ∧ s.sum = n.choose 2 ∧
  (∀ j : ℕ, 0 < j → j < n →
    if strict then j.choose 2 < (s.take j).sum else j.choose 2 ≤ (s.take j).sum) ∧
  (∀ i : ℕ, i < n/2 → s[i]! + s[n-1-i]! = n-1)

def SCS (n : ℕ) := Nat.card {s : List ℕ // Scores False n s}
def SSCS (n : ℕ) := Nat.card {s : List ℕ // Scores True n s}

theorem half_finite (m : ℕ) : Finite {u : List ℕ // Half m u} := by
  let f : {u : List ℕ // Half m u} → Fin m → Fin (m+1) := fun u i =>
    have hi : i.val < u.val.length := u.property.1.symm ▸ i.isLt
    ⟨u.val[i.val], Nat.lt_succ_of_le (u.property.2.2.1 _ (getElem_mem hi))⟩
  refine Finite.of_injective f ?_
  intro u v eq
  apply Subtype.ext
  refine ext_getElem (u.2.1.trans v.2.1.symm) ?_
  intro i hi _
  have lt : i < m := by rwa [← u.2.1]
  exact congrArg Fin.val (congrFun eq ⟨i,lt⟩)

namespace Landau
variable {P : Prop} {m n : ℕ} {s t u : List ℕ}

theorem front (h : Scores P n s) : Half (n/2) (s.take (n/2)) := by
  obtain ⟨len,ord,_,pr,sym⟩ := h
  refine ⟨by rw [length_take]; omega,ord.take,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_iff_getElem.mp ha
    have ti := hi
    rw [length_take] at ti
    have l : i < s.length := by omega
    have r : n-1-i < s.length := by omega
    have p := pairwise_iff_getElem.mp ord i (n-1-i) l r (by omega)
    have q := sym i (by omega)
    rw [getElem!_pos s _ l,getElem!_pos s _ r] at q
    rw [getElem_take]
    omega
  intro j hj
  rw [take_take,min_eq_left hj]
  by_cases z : j=0
  · simp [z]
  have q := pr j (by omega) (by omega)
  split at q <;> omega

theorem same_first (eq : s.take m = t.take m) (i : ℕ) (hi : i < m) :
    s[i]! = t[i]! := by
  have e := congrArg (fun l : List ℕ => l[i]?) eq
  simp only [getElem?_take,hi,↓reduceIte] at e
  simp [getElem!_def,e]

theorem unique (h : Scores P n s) (g : Scores P n t)
    (eq : s.take (n/2) = t.take (n/2)) : s=t := by
  obtain ⟨ls,_,ss,_,hs⟩ := h
  obtain ⟨lt,_,st,_,ht⟩ := g
  have back : s.drop (n-n/2) = t.drop (n-n/2) := by
    refine ext_getElem (by simp [ls,lt]) ?_
    intro i hi _
    rw [length_drop] at hi
    let j := n/2-1-i
    have hj : j < n/2 := by unfold j; omega
    have x := hs j hj
    have y := ht j hj
    rw [same_first eq j hj] at x
    have a : n-1-j = n-n/2+i := by unfold j; omega
    rw [a,getElem!_pos s _ (show n-n/2+i < s.length by omega)] at x
    rw [a,getElem!_pos t (n-n/2+i) (show n-n/2+i < t.length by omega)] at y
    rw [getElem_drop,getElem_drop]
    omega
  have mid : s.drop (n/2) = t.drop (n/2) := by
    by_cases e : n-n/2=n/2
    · rwa [e] at back
    have l : n/2<s.length := by omega
    have r : n/2<t.length := by omega
    rw [show n-n/2=n/2+1 by omega] at back
    have x := sum_take_add_sum_drop s (n/2)
    have y := sum_take_add_sum_drop t (n/2)
    rw [eq,drop_eq_getElem_cons l,back,sum_cons] at x
    rw [drop_eq_getElem_cons r,sum_cons] at y
    rw [drop_eq_getElem_cons l,drop_eq_getElem_cons r,back]
    congr 1; omega
  calc
    _ = s.take (n/2) ++ s.drop (n/2) := (take_append_drop ..).symm
    _ = t := by rw [eq,mid,take_append_drop]

def project (P : Prop) (n : ℕ) :
    {s : List ℕ // Scores P n s} → {u : List ℕ // Half (n/2) u} :=
  fun s => ⟨_,front s.2⟩

theorem inject (P : Prop) (n : ℕ) : Function.Injective (project P n) :=
  fun s t eq => Subtype.ext (unique s.2 t.2 (congrArg Subtype.val eq))

theorem finite (P : Prop) (n : ℕ) : Finite {s : List ℕ // Scores P n s} := by
  let _ : Finite {u : List ℕ // Half (n/2) u} := half_finite (n/2)
  exact Finite.of_injective _ (inject P n)

theorem upper (P : Prop) (n : ℕ) : Nat.card {s : List ℕ // Scores P n s} ≤ A (n/2) := by
  let _ : Finite {u : List ℕ // Half (n/2) u} := half_finite (n/2)
  exact Nat.card_le_card_of_injective _ (inject P n)

def stem (m : ℕ) (u : List ℕ) := u.map (·+1) ++ [m+1,m+1]

theorem length_stem (h : Half m u) : (stem m u).length = m+2 := by
  simp [stem,h.1]

theorem stem_bound (h : Half m u) : ∀ a ∈ stem m u, a ≤ m+1 := by
  intro a ha
  simp [stem] at ha
  rcases ha with ⟨b,hb,rfl⟩ | rfl
  · exact Nat.succ_le_succ (h.2.2.1 b hb)
  · exact le_rfl

theorem stem_sort (h : Half m u) : (stem m u).Pairwise (· ≤ ·) := by
  refine pairwise_append.mpr ⟨h.2.1.map _ (fun a b h => Nat.succ_le_succ h),
    by simp,?_⟩
  intro x hx y hy
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
  have := h.2.2.1 _ hb
  simp at hy; omega

theorem stem_inject (m : ℕ) : Function.Injective (stem m) := by
  intro u v eq
  exact map_injective_iff.mpr Nat.succ_injective (append_cancel_right eq)

theorem sum_succ (l : List ℕ) : (l.map (·+1)).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [map_cons,sum_cons,length_cons,ih]
    omega

theorem stem_prefix (h : Half m u) {j : ℕ} (a : 0 < j) (b : j ≤ m+2) :
    j.choose 2 < ((stem m u).take j).sum := by
  by_cases c : j ≤ m
  · have q := h.2.2.2 _ c
    have v : j ≤ (u.map (·+1)).length := by rw [length_map,h.1]; omega
    rw [stem,take_append_of_le_length v,← map_take,sum_succ,length_take,h.1]
    omega
  have q := h.2.2.2 _ le_rfl
  rw [take_of_length_le h.1.le] at q
  have r : m.choose 2 < (u.map (·+1)).sum + 1 := by rw [sum_succ]; omega
  have t : (m+1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
  have v : (m+2).choose 2 = m+1 + (m+1).choose 2 := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
  rw [stem,take_append,length_map,h.1,take_of_length_le (by rw [length_map,h.1];omega),
    sum_append]
  rcases (show j=m+1 ∨ j=m+2 by omega) with rfl|rfl
  · rw [show m+1-m=1 by omega]
    simp only [take_succ_cons,take_zero,sum_cons,sum_nil]
    omega
  · rw [show m+2-m=2 by omega]
    simp only [take_succ_cons,take_zero,sum_cons,sum_nil]
    omega

def middle (n : ℕ) : List ℕ := if n%2=0 then [] else [n/2]
def reflect (n : ℕ) (l : List ℕ) := l.reverse.map (fun x => n-1-x)
def fill (n : ℕ) (l : List ℕ) := l ++ middle n ++ reflect n l

theorem mid_len (n : ℕ) : (middle n).length = n%2 := by
  unfold middle
  split <;> simp only [length_nil,length_cons] <;> omega

theorem mid_val (n : ℕ) (a : ℕ) (h : a ∈ middle n) : a=n/2 := by
  unfold middle at h
  split at h <;> simp_all

theorem fill_len (ls : s.length=n/2) : (fill n s).length = n := by
  simp only [fill,reflect,length_append,mid_len,length_map,length_reverse,ls]
  omega

theorem fill_sort (hs : s.Pairwise (· ≤ ·)) (cap : ∀ a ∈ s, a < n/2) :
    (fill n s).Pairwise (· ≤ ·) := by
  unfold fill
  refine pairwise_append.mpr ⟨?_,?_,?_⟩
  · refine pairwise_append.mpr ⟨hs,by unfold middle; split <;> simp,?_⟩
    intro x hx y hy
    rw [mid_val n y hy]
    exact (cap x hx).le
  · rw [reflect,pairwise_map,pairwise_reverse]
    exact hs.imp (fun h => Nat.sub_le_sub_left h _)
  · intro x hx y hy
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    have cb := cap b (mem_reverse.mp hb)
    rcases mem_append.mp hx with q|q
    · have := cap x q; omega
    · rw [mid_val n x q]; omega

theorem fill_symm (ls : s.length=n/2) (cap : ∀ a ∈ s, a < n/2)
    (i : ℕ) (hi : i < n/2) : (fill n s)[i]! + (fill n s)[n-1-i]! = n-1 := by
  have l : i < s.length := by omega
  have k : (s ++ middle n).length = n - n/2 := by rw [length_append,ls,mid_len]; omega
  have f := fill_len ls
  rw [getElem!_pos (fill n s) i (by omega),getElem!_pos (fill n s) (n-1-i) (by omega)]
  unfold fill reflect
  rw [getElem_append_left (by omega),getElem_append_left l,
    getElem_append_right (by omega),getElem_map,getElem_reverse]
  have b := cap _ (getElem_mem l)
  have e : s.length - 1 - (n-1-i-(s ++ middle n).length)=i := by omega
  simp only [e]
  omega

theorem sum_reflect (cap : ∀ a ∈ s, a < n/2) :
    s.sum + (reflect n s).sum = s.length*(n-1) := by
  rw [reflect,map_reverse,sum_reverse]
  induction s with
  | nil => simp
  | cons a l ih =>
    have u := cap a (by simp)
    have v := ih fun x h => cap x (mem_cons_of_mem _ h)
    rw [map_cons,sum_cons,sum_cons,length_cons,add_mul,one_mul]
    omega

theorem fill_sum (ls : s.length=n/2) (cap : ∀ a ∈ s, a < n/2) :
    (fill n s).sum = n.choose 2 := by
  have x := sum_reflect cap
  rw [ls] at x
  rw [fill,sum_append,sum_append,middle]
  split
  · rename_i e
    have y := Nat.two_mul_choose_two n
    have z := congrArg (fun k => k*(n-1)) (show n = n/2+n/2 by omega)
    simp only [add_mul] at z
    rw [sum_nil]
    omega
  · rename_i e
    have y := Nat.two_mul_choose_two n
    have z := congrArg (fun k => k*(n-1)) (show n = n/2+n/2+1 by omega)
    simp only [add_mul,one_mul] at z
    rw [sum_cons,sum_nil]
    omega

theorem fill_prefix (ls : s.length=n/2) {j : ℕ} (hj : j ≤ n/2) :
    (fill n s).take j = s.take j := by
  rw [fill,take_append_of_le_length (by rw [length_append];omega),
    take_append_of_le_length (by omega)]

theorem complement (ls : s.length=n/2) {j : ℕ} (hj : n/2 < j) (hu : j < n) :
    (fill n s).drop j = reflect n (s.take (n-j)) := by
  have len : (s ++ middle n).length = n-n/2 := by rw [length_append,ls,mid_len]; omega
  have nil : (s ++ middle n).drop j = [] := by
    rw [← length_eq_zero_iff,length_drop]; omega
  rw [fill,drop_append,nil,nil_append,reflect,← map_drop,drop_reverse,reflect]
  rw [show s.length - (j - (s ++ middle n).length) = n-j by omega]

theorem choose_identity {j : ℕ} (hj : 0<j) (hu : j<n) :
    n.choose 2 + (n-j).choose 2 = j.choose 2 + (n-j)*(n-1) := by
  have alg (a b : ℕ) :
      (a+1+(b+1)).choose 2 + (b+1).choose 2 =
      (a+1).choose 2 + (b+1)*((a+1+(b+1))-1) := by
    have x := Nat.two_mul_choose_two (a+1+(b+1))
    have y := Nat.two_mul_choose_two (a+1)
    have z := Nat.two_mul_choose_two (b+1)
    simp only [Nat.add_sub_cancel] at x y z ⊢
    rw [show a+1+(b+1)-1 = a+1+b by omega] at x ⊢
    nlinarith
  have t := alg (j-1) (n-j-1)
  rwa [show j-1+1=j by omega,show n-j-1+1=n-j by omega,
    show j+(n-j)=n by omega] at t

theorem extend (P : Prop) (ls : s.length=n/2) (hs : s.Pairwise (· ≤ ·))
    (cap : ∀ a ∈ s, a < n/2)
    (pr : ∀ j, 0<j → j ≤ n/2 → j.choose 2 < (s.take j).sum) :
    Scores P n (fill n s) := by
  have total := fill_sum ls cap
  refine ⟨fill_len ls,fill_sort hs cap,total,?_,fill_symm ls cap⟩
  intro j hj hu
  have strong : j.choose 2 < ((fill n s).take j).sum := by
    by_cases low : j ≤ n/2
    · rw [fill_prefix ls low]
      exact pr j hj low
    have x := sum_take_add_sum_drop (fill n s) j
    rw [total,complement ls (by omega) hu] at x
    have y := sum_reflect (s:=s.take (n-j)) (fun a h => cap _ (mem_of_mem_take h))
    rw [length_take,ls,min_eq_left (by omega)] at y
    have z := choose_identity hj hu
    have q := pr (n-j) (by omega) (by omega)
    omega
  split <;> omega

theorem strong_fill (P : Prop) (hn : 4 ≤ n) (h : Half (n/2-2) u) :
    Scores P n (fill n (stem (n/2-2) u)) := by
  refine extend P (by rw [length_stem h];omega) (stem_sort h) ?_ ?_
  · intro a ha
    have := stem_bound h a ha
    omega
  · intro j hj hu
    exact stem_prefix h hj (by omega)

theorem lower (P : Prop) (n : ℕ) (hn : 4 ≤ n) :
    A (n/2-2) ≤ Nat.card {s : List ℕ // Scores P n s} := by
  let _ : Finite {s : List ℕ // Scores P n s} := finite P n
  let f : {u : List ℕ // Half (n/2-2) u} → {s : List ℕ // Scores P n s} :=
    fun u => ⟨_,strong_fill P hn u.2⟩
  refine Nat.card_le_card_of_injective f ?_
  intro u v eq
  have eq' := congrArg (fun x => x.val.take (n/2)) eq
  change (fill n (stem (n/2-2) u.val)).take _ = (fill n (stem (n/2-2) v.val)).take _ at eq'
  have l : (stem (n/2-2) u.val).length = n/2 := by rw [length_stem u.2]; omega
  have r : (stem (n/2-2) v.val).length = n/2 := by rw [length_stem v.2]; omega
  rw [fill_prefix l le_rfl,fill_prefix r le_rfl,take_of_length_le l.le,
    take_of_length_le r.le] at eq'
  exact Subtype.ext (stem_inject _ eq')

end Landau

theorem scs_bounds (n : ℕ) (hn : 4 ≤ n) :
    A (n/2-2) ≤ SCS n ∧ SCS n ≤ A (n/2) :=
  ⟨Landau.lower False n hn,Landau.upper False n⟩

theorem sscs_bounds (n : ℕ) (hn : 4 ≤ n) :
    A (n/2-2) ≤ SSCS n ∧ SSCS n ≤ A (n/2) :=
  ⟨Landau.lower True n hn,Landau.upper True n⟩

end
end Score

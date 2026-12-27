import PairCost

/-! Both information regimes reduce to threshold cuts with different charges. -/
noncomputable section
open Finset
open scoped Classical
namespace Queue

variable {I : Type} [Fintype I] [LinearOrder I]
variable {b : I → ℝ} {a c : ℝ} {S : Finset I}

def risks (a c : ℝ) (b : I → ℝ) (P Q : Plan I) : Risk :=
  (flow P b a c - offInc a c b, flow Q b c a - offDec a c b)

def Static (a c : ℝ) (b : I → ℝ) (r : Risk) :=
  ∃ P, risks a c b P P = r

/-- Before the first uncertain job, the two branches must be indistinguishable. -/
def Compatible (P Q : Plan I) :=
  (∀ i, P.slot i = 0 ↔ Q.slot i = 0) ∧ (∀ i, P.slot i = 0 → P.key i = Q.key i)

def Adaptive (a c : ℝ) (b : I → ℝ) (r : Risk) :=
  ∃ P Q, Compatible P Q ∧ risks a c b P Q = r

def edge (a c : ℝ) (b : I → ℝ) (i : I) := min (b i - a) (c - b i)
def core (a c : ℝ) (b : I → ℝ) (i : I) := c - a - edge a c b i
def wait (a : ℝ) (b : I → ℝ) (i : I) := b i - a
def delay (a c : ℝ) (b : I → ℝ) (i : I) := max (a+c-2*b i) 0

theorem combine {P Q : Plan I} {p q : I → ℝ}
    (hf : ∀ i, (if i ∈ S then p i else 0) ≤ liftInc a c (b i) (P.slot i))
    (hg : ∀ i, (if i ∈ S then 0 else q i) ≤ liftDec a c (b i) (Q.slot i)) :
    (bill p q S).1 ≤ (risks a c b P Q).1 ∧ (bill p q S).2 ≤ (risks a c b P Q).2 := by
  have h₁ := sum_le_sum (s:=univ) fun i _ => hf i
  have h₂ := sum_le_sum (s:=univ) fun i _ => hg i
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at h₁
  rw [sum_ite,sum_const_zero,zero_add,show univ.filter (fun i => i ∉ S) = Sᶜ by ext; simp] at h₂
  simp only [risks,bill,splitInc,splitDec]
  constructor
  · exact h₁.trans (le_add_of_nonneg_left (sub_nonneg.mpr (internal_min P b)))
  · exact h₂.trans (le_add_of_nonneg_left (sub_nonneg.mpr (internal_min Q b)))

theorem realize {P Q : Plan I} {p q : I → ℝ} (hp : Sorted P b) (hq : Sorted Q b)
    (hf : ∀ i, liftInc a c (b i) (P.slot i) = if i ∈ S then p i else 0)
    (hg : ∀ i, liftDec a c (b i) (Q.slot i) = if i ∈ S then 0 else q i) :
    risks a c b P Q = bill p q S := by
  simp only [risks,bill,splitInc,splitDec,internal_sorted hp,internal_sorted hq,sub_self,
    zero_add,hf,hg]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_ite,sum_const_zero,zero_add,
    show univ.filter (fun i => i ∉ S) = Sᶜ by ext; simp]

omit [Fintype I] [LinearOrder I] in
theorem block_inc (a c x : ℝ) : liftInc a c x (block a c x) = min (x-a) (c-x) := by
  unfold block
  split
  next h =>
    simp only [liftInc,cross,ite_true,min_eq_left (show x-a ≤ c-x by linarith)]
    ring
  next h =>
    rw [min_eq_right (show c-x ≤ x-a by linarith)]
    norm_num [liftInc,cross]

omit [Fintype I] [LinearOrder I] in
theorem middle_dec (a c x : ℝ) :
    liftDec a c x 1 = c - a - min (x-a) (c-x) := by
  norm_num [liftDec,cross]
  rcases le_total (2*x) (a+c) with h|h
  · rw [min_eq_left h,min_eq_left (show x-a ≤ c-x by linarith)]
    ring
  · rw [min_eq_right h,min_eq_right (show c-x ≤ x-a by linarith)]
    ring

omit [Fintype I] [LinearOrder I] in
theorem static_charges (ht : Times a c b) :
    Opposed (edge a c b) (core a c b) := by
  refine ⟨fun i => le_min (sub_nonneg.mpr (ht.left i)) (sub_nonneg.mpr (ht.right i)),?_,?_⟩
  · intro i
    unfold core edge
    linarith [min_le_left (b i - a) (c - b i),ht.right i]
  exact fun _ _ h => sub_le_sub_left h _

omit [Fintype I] [LinearOrder I] in
theorem adaptive_charges (ht : Times a c b) :
    Opposed (wait a b) (delay a c b) := by
  refine ⟨fun i => sub_nonneg.mpr (ht.left i),fun _ => le_max_right _ _,?_⟩
  intro i j h
  unfold wait at h
  unfold delay
  exact max_le_max (by linarith) le_rfl

def place (a c : ℝ) (b : I → ℝ) (S : Finset I) (i : I) : Fin 3 :=
  if i ∈ S then block a c (b i) else 1

omit [Fintype I] in
theorem place_sorted (hs : Cut (edge a c b) S) : Sorted ⟨place a c b S,b⟩ b := by
  apply sorted_slots
  intro i j h
  have h₁ : i ∈ S → j ∉ S → 2*b i ≤ a+c → b i ≤ b j := by
    intro hi hj h
    have hv := hs i hi j hj
    rw [edge,edge,min_eq_left (show b i - a ≤ c - b i by linarith)] at hv
    linarith [(le_min_iff.mp hv).1]
  have h₂ : j ∈ S → i ∉ S → a+c < 2*b j → b i ≤ b j := by
    intro hj hi h
    have hv := hs j hj i hi
    rw [edge,edge,min_eq_right (show c - b j ≤ b j - a by linarith)] at hv
    linarith [(le_min_iff.mp hv).2]
  unfold place block at h
  split_ifs at h <;> first | omega | linarith | solve_by_elim [lt_of_not_ge]

theorem static_model (ht : Times a c b) : Model (edge a c b) (core a c b) (Static a c b) := by
  refine ⟨static_charges ht,?_,?_⟩
  · rintro _ ⟨P,rfl⟩
    let T := univ.filter fun i => P.slot i ≠ 1
    refine ⟨T,combine ?_ ?_⟩
    · intro i
      simp only [T,mem_filter,mem_univ,true_and,edge,liftInc,cross]
      split_ifs <;> first | omega | linarith [min_le_left (b i-a) (c-b i),min_le_right (b i-a) (c-b i)]
    · intro i
      simp only [T,mem_filter,mem_univ,true_and]
      by_cases he : P.slot i = 1
      · simp [he,middle_dec,core,edge]
      rw [ite_eq_left he,liftDec,cross]
      split_ifs <;> linarith [min_le_left (2*b i) (a+c),min_le_right (2*b i) (a+c),ht.left i]
  · intro S hs
    refine ⟨_,realize (place_sorted hs) (place_sorted hs) ?_ ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · simp [place,hi,block_inc,edge]
      simp [place,hi,liftInc,cross]
    intro i
    by_cases hi : i ∈ S
    · simp [place,hi,block_dec]
    simp [place,hi,middle_dec,core,edge]

theorem adaptive_cut (hs : Cut (wait a b) S) (hl : ∀ i ∈ S, 2*b i ≤ a+c) :
    Adaptive a c b (bill (wait a b) (delay a c b) S) := by
  let f := fun (t : Fin 3) (i : I) => if i ∈ S then (0 : Fin 3) else t
  have hm (t : Fin 3) : Sorted ⟨f t,b⟩ b := by
    apply sorted_slots
    intro i j h
    unfold f at h
    split_ifs at h with hi hj <;> try omega
    exact sub_le_sub_iff_right a |>.mp (hs i hi j hj)
  refine ⟨⟨f 1,b⟩,⟨f 2,b⟩,?_,realize (hm 1) (hm 2) ?_ ?_⟩
  · exact ⟨fun i => by by_cases hi : i ∈ S <;> simp [f,hi],fun _ _ => rfl⟩
  · intro i
    by_cases hi : i ∈ S <;> simp [f,hi,liftInc,cross,wait]
    ring
  intro i
  by_cases hi : i ∈ S
  · simp [f,hi,liftDec,cross,min_eq_left (hl i hi)]
  simp [f,hi,liftDec,cross,delay]
  rcases le_total (2*b i) (a+c) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]
  ring

theorem adaptive_model (ht : Times a c b) : Model (wait a b) (delay a c b) (Up (Adaptive a c b)) := by
  refine ⟨adaptive_charges ht,?_,?_⟩
  · rintro r ⟨_,⟨P,Q,hc,rfl⟩,h₁,h₂⟩
    let T := univ.filter fun i => P.slot i = 0
    suffices hh : (bill (wait a b) (delay a c b) T).1 ≤ (risks a c b P Q).1 ∧
        (bill (wait a b) (delay a c b) T).2 ≤ (risks a c b P Q).2 from
      ⟨T,hh.1.trans h₁,hh.2.trans h₂⟩
    refine combine ?_ ?_
    · intro i
      simp only [T,mem_filter,mem_univ,true_and,wait,liftInc,cross]
      split_ifs <;> linarith [ht.left i,ht.right i]
    intro i
    simp only [T,mem_filter,mem_univ,true_and,hc.1,delay,liftDec,cross]
    split_ifs <;> first | linarith [min_le_left (2*b i) (a+c),min_le_right (2*b i) (a+c)] |
      apply max_le <;> linarith [min_le_left (2*b i) (a+c),min_le_right (2*b i) (a+c),ht.left i]
  intro S hs
  let T := S.filter fun i => 2*b i ≤ a+c
  have hT : Cut (wait a b) T := by
    intro i hi j hj
    obtain ⟨h₀,hl⟩ := mem_filter.mp hi
    by_cases he : j ∈ S
    · have hn : ¬2*b j ≤ a+c := fun h => hj (mem_filter.mpr ⟨he,h⟩)
      unfold wait
      linarith
    exact hs _ h₀ _ he
  refine ⟨_,adaptive_cut hT (fun i hi => (mem_filter.mp hi).2),?_,?_⟩
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => (adaptive_charges ht).lo i)
  have hu : Sᶜ ⊆ Tᶜ := fun i hi => mem_compl.mpr (fun h => mem_compl.mp hi (mem_filter.mp h).1)
  apply le_of_eq
  symm
  refine sum_subset hu (fun i hi hj => ?_)
  have hn : ¬2*b i ≤ a+c :=
    fun h => mem_compl.mp hi (mem_filter.mpr ⟨notMem_compl.mp hj,h⟩)
  exact max_eq_right (by linarith)

end Queue

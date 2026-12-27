import Bundles

noncomputable section
namespace Fusion
variable {ι : Type*}

variable [Fintype ι] (M : Mass ι) (a : Action ι) (U : List (Action ι))

def preserves :=
  ∀ x q, a.graph.tight q x →
    a.graph.tight q (prox M (totals U).graph (x+(totals U).bias))

theorem link (x : ι → ℝ) (q : Flow ι) (hq : a.graph.box q) :
    prox M (totals (a::U)).graph (shift M x q + (totals U).bias) = feed M U x ↔
      a.graph.tight q (feed M U x) ∧
      prox M (totals U).graph (x+(totals U).bias) = feed M U x := by
  obtain ⟨r,hr,he⟩ := thread M U x
  have b := joint_iff a.graph _ q r (feed M U x) M hq hr
  rw [← he,← commute_shift] at b
  exact b

theorem decompose (h : agrees M (a::U)) (x : ι → ℝ) (q : Flow ι)
    (hq : a.graph.tight q x) :
    a.graph.tight q (feed M U x) ∧
      prox M (totals U).graph (x+(totals U).bias) = feed M U x := by
  apply (link M a U x q hq.1).mp
  have e := h (shift M x q - a.bias)
  change prox M _ (_ + (a.bias + (totals U).bias)) = feed M (a::U) _ at e
  rw [← add_assoc,sub_add_cancel,feed,sub_add_cancel,inverse M _ _ _ hq] at e
  exact e

theorem recursion : agrees M (a::U) ↔ preserves M a U ∧ agrees M U := by
  constructor
  · intro h
    constructor
    · intro x q hq
      obtain ⟨ha,hb⟩ := decompose M a U h x q hq
      rwa [hb]
    intro x
    exact (decompose M a U h x _ (a.graph.greedy_tight x)).2
  rintro ⟨h,e⟩ y
  obtain ⟨q,hq⟩ := optimal_flow M a.graph (y+a.bias)
  have ht := h _ _ hq.1
  rw [e] at ht
  have b := (link M a U _ q hq.1.1).mpr ⟨ht,e _⟩
  rw [← hq.2,add_assoc] at b
  exact b

theorem tail_ok (A : Window ι) (L : List (Window ι))
    (h : reliable M (A::L)) : reliable M L :=
  fun _ d => ((recursion M _ _).mp (h _ (.cons (Window.inhabited A) d))).2

theorem reduction (A : Window ι) (L : List (Window ι)) :
    reliable M (A::L) ↔
      secure M A.graph (bounds L).graph (bounds L).noise ∧ reliable M L := by
  constructor
  · intro h
    refine ⟨?_,tail_ok M A L h⟩
    intro G hg H hh x y q hq hn
    have ha : A.admits ⟨G,0⟩ := ⟨hg,(Window.inhabited A).2⟩
    have hb : (bounds L).admits ⟨H,y-x⟩ := ⟨hh,hn⟩
    obtain ⟨V,hv,ht⟩ := (sums L _).mp hb
    have hc := ((recursion M _ _).mp (h _ (.cons ha hv))).1 x q hq
    rw [ht] at hc
    change G.tight q (prox M H (x+(y-x))) at hc
    rwa [add_comm x,sub_add_cancel] at hc
  rintro ⟨h,e⟩ _ hv
  cases hv with
  | @cons _ b _ V hb hv =>
    refine (recursion M b V).mpr ⟨?_,e V hv⟩
    intro x q hq
    refine h _ hb.1 _ hv.legal.1 x _ q hq ?_
    intro i
    simpa using hv.legal.2 i

end Fusion

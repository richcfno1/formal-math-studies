import Rates

namespace Harmonic.Mark

open SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rooted G}
variable (M : Mark R) {x y : V}

noncomputable def credit (d : ℕ) (y : V) : ℚ :=
  if M.a y then mid d + (if M.b y then 1 else 0) else top d

noncomputable def down (x : V) := ∑ y ∈ R.kids x, M.credit (G.degree x) y

noncomputable def surplus (x : V) :=
  M.down x + rate (G.degree (R.par x)) (G.degree x) -
    M.credit (G.degree (R.par x)) x - 7*M.cost x

noncomputable def origin :=
  M.down R.root-7*M.cost R.root-7*M.extra

theorem start (n : x ≠ R.root) (h : M.a x) : 2 ≤ G.degree x := by
  obtain ⟨y,l,_⟩ := (M.selected x).mp h
  have t := Finset.card_pos.mpr ⟨y,l⟩
  rw [← R.count n]
  omega

theorem creditMin (d : ℕ) (y : V) : mid d ≤ M.credit d y := by
  unfold credit
  split_ifs <;> first | exact ordered d | linarith

theorem creditReq (d : ℕ) (q : 2 ≤ d) (h : M.b y) :
    mid d+bump d ≤ M.credit d y := by
  unfold credit
  rw [ite_eq_left h]
  split
  · unfold bump; split <;> linarith
  exact bump_le q

theorem downMin (x : V) : ((R.kids x).card:ℚ)*mid (G.degree x) ≤ M.down x := by
  have l := Finset.sum_le_sum (s:=R.kids x) (fun i _ => M.creditMin (G.degree x) i)
  simpa [down] using l

theorem downEq (h : M.b x) :
    M.down x=((R.kids x).card:ℚ)*top (G.degree x) := by
  have e : M.down x=∑ _ ∈ R.kids x, top (G.degree x) := by
    apply Finset.sum_congr rfl
    intro y q
    exact ite_eq_right ((M.request x).mp h y q)
  simpa using e

theorem downPlus (h : M.a x) (d : 2 ≤ G.degree x) :
    ((R.kids x).card:ℚ)*mid (G.degree x)+bump (G.degree x) ≤ M.down x := by
  obtain ⟨y,l,t⟩ := (M.selected x).mp h
  have b := Finset.sum_le_sum (s:=(R.kids x).erase y) (fun i _ => M.creditMin (G.degree x) i)
  have g := M.creditReq (G.degree x) d t
  have w : ((R.kids x).card:ℚ)*mid (G.degree x) =
      ∑ _ ∈ R.kids x, mid (G.degree x) := by simp
  unfold down
  rw [w,←Finset.sum_erase_add _ _ l,←Finset.sum_erase_add (R.kids x)
    (M.credit (G.degree x)) l]
  linarith

theorem noMark (n : x ≠ R.root) (h : ¬ M.a x) (d : 2 ≤ G.degree x) :
    4 ≤ M.surplus x ∧ (3 ≤ G.degree x → 6 ≤ M.surplus x) := by
  have a := M.downMin x
  have q := parent0 (R.parLarge n) (show 1 ≤ G.degree x by omega)
  have t := lowA d
  unfold surplus credit cost
  rw [ite_eq_right h,ite_eq_right h]
  have z : ((R.kids x).card:ℚ)=(G.degree x:ℚ)-1 :=
    eq_sub_of_add_eq (by exact_mod_cast R.count n)
  rw [z] at a
  constructor
  · push_cast; linarith [t.1]
  intro b
  push_cast
  linarith [t.2 b]

theorem marked (n : x ≠ R.root) (h : M.a x) :
    0 ≤ M.surplus x ∧ (3 ≤ G.degree x → 2 ≤ M.surplus x) := by
  have d := M.start n h
  have q := parent1 (R.parLarge n) d
  have z : ((R.kids x).card:ℚ)=(G.degree x:ℚ)-1 :=
    eq_sub_of_add_eq (by exact_mod_cast R.count n)
  unfold surplus credit cost
  rw [ite_eq_left h,ite_eq_left h]
  by_cases g : M.b x
  · have t := lowB d
    rw [M.downEq g,z,ite_eq_left g]
    push_cast
    refine ⟨by linarith [t.1],fun b => by linarith [t.2 b]⟩
  have a := M.downPlus h d
  have t := lowC d
  rw [z] at a
  rw [ite_eq_right g]
  push_cast
  exact ⟨by linarith [t.1],fun b => by linarith [t.2 b]⟩

theorem leaf (n : x ≠ R.root) (d : G.degree x ≤ 1) : M.surplus x=0 := by
  have u := R.count n
  have e : G.degree x=1 := by omega
  have a : ¬ M.a x := fun h => (by have := M.start n h; omega)
  have c : R.kids x=∅ := Finset.card_eq_zero.mp (by omega)
  simp [surplus,down,credit,c,cost,a,e,top]

theorem nonneg (n : x ≠ R.root) :
    0 ≤ M.surplus x ∧ (3 ≤ G.degree x → 2 ≤ M.surplus x) := by
  by_cases d : 2 ≤ G.degree x
  · by_cases a : M.a x
    · exact M.marked n a
    have z := M.noMark n a d
    exact ⟨by linarith [z.1],fun b => by linarith [z.2 b]⟩
  rw [M.leaf n (by omega)]
  exact ⟨le_rfl,by omega⟩

end Harmonic.Mark

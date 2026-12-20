import Corona

namespace Roman

open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {H : SimpleGraph V} {f : V × Bool → Fin 3} {r : V → V}

def issue (H : SimpleGraph V) (f : V × Bool → Fin 3) (r : V → V) (v : V) : Finset V :=
  if f (pt v)=2 then
    if f (leaf v)=0 then {v} else {v,r v}
  else if f (pt v)=1 then
    if ∃ u, H.Adj v u ∧ f (pt u)=2 then {v} else {r v}
  else ∅

theorem leafZero (h : QTR (corona H) f) {v : V} (e : f (leaf v)=0) :
    f (pt v)=2 := by
  obtain ⟨y,a,b⟩ := h.1 _ e
  rwa [sole a] at b

theorem leafTwo (h : QTR (corona H) f) {v : V} (e : f (leaf v)=2) :
    f (pt v) ≠ 0 := by
  obtain ⟨y,a,b⟩ := h.2 _ e
  rwa [sole a] at b

theorem allowance (h : QTR (corona H) f) (r : V → V) (v : V) :
    1 + #(issue H f r v) ≤ (f (leaf v)).val+(f (pt v)).val := by
  have b := leafZero h (v:=v)
  have z : #({v,r v} : Finset V) ≤ 2 := by simpa using card_insert_le v {r v}
  unfold issue
  split_ifs <;> first | omega | (simp only [card_singleton,card_empty]; omega)

theorem pointTwo (H : SimpleGraph V) (r : V → V) {v : V} (a : f (pt v)=2) :
    v ∈ issue H f r v := by
  unfold issue
  split_ifs <;> simp_all

theorem provision (h : QTR (corona H) f) (a : ∀ v, H.Adj v (r v)) (x : V) :
    ∃ u y, y ∈ issue H f r u ∧ H.Adj x y := by
  by_cases g : ∃ u, H.Adj x u ∧ f (pt u)=2
  · obtain ⟨u,b,c⟩ := g
    exact ⟨u,u,pointTwo H r c,b⟩
  have t : f (pt x) ≠ 0 := by
    intro q
    obtain ⟨w,b,c⟩ := h.1 _ q
    rcases branches b with rfl|⟨v,d,rfl⟩
    · exact leafTwo h c q
    exact g ⟨v,d,c⟩
  by_cases z : f (pt x)=2
  · obtain ⟨w,b,c⟩ := h.2 _ z
    rcases branches b with rfl|⟨v,d,rfl⟩
    · exact ⟨x,r x,by simp [issue,z,c],a x⟩
    have u : f (pt v) ≠ 2 := fun e => g ⟨v,d,e⟩
    have v1 : f (pt v)=1 := by omega
    have s : ∃ y, H.Adj v y ∧ f (pt y)=2 := ⟨x,d.symm,z⟩
    exact ⟨v,v,by simp [issue,v1,s],d⟩
  have x1 : f (pt x)=1 := by omega
  exact ⟨x,r x,by simp [issue,x1,g],a x⟩

def liftColors (D : Finset V) : V × Bool → Fin 3 := fun w =>
  if w.2 then if w.1 ∈ D then 0 else 1 else if w.1 ∈ D then 2 else 0

theorem liftValid {D : Finset V} (h : Tot H D) : QTR (corona H) (liftColors D) := by
  constructor
  · rintro ⟨x,_|_⟩ e
    · obtain ⟨u,p,q⟩ := h x
      exact ⟨_,lifted q,by simp [liftColors,p]⟩
    have t : x ∈ D := by simpa [liftColors] using e
    exact ⟨_,(incident H x).symm,by simp [liftColors,t]⟩
  · rintro ⟨x,_|_⟩ e
    · obtain ⟨u,p,q⟩ := h x
      exact ⟨_,lifted q,by simp [liftColors,p]⟩
    simp [liftColors] at e
    split at e <;> omega

variable [Fintype V]

theorem liftWeight (D : Finset V) : weight (liftColors D)=Fintype.card V + #D := by
  rw [weight,Fintype.sum_prod_type,←counting D,
    show Fintype.card V=∑ _ : V, (1:ℕ) by simp,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases t : i ∈ D <;> simp [liftColors,t]

theorem coronaLower (n : NoIso H) (h : QTR (corona H) f) :
    Fintype.card V+total H ≤ weight f := by
  choose r a using n
  have t : Tot H (univ.biUnion (issue H f r)) := by
    intro x
    obtain ⟨u,y,b,c⟩ := provision h a x
    exact ⟨y,mem_biUnion.mpr ⟨u,mem_univ _,b⟩,c⟩
  have l : total H ≤ ∑ x, #(issue H f r x) := (min_le t).trans card_biUnion_le
  refine (Nat.add_le_add_left l _).trans ?_
  rw [weight,Fintype.sum_prod_type,show Fintype.card V=∑ _ : V, (1:ℕ) by simp,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  exact allowance h r i

theorem coronaFormula (n : NoIso H) :
    quasi (corona H)=Fintype.card V+total H := by
  obtain ⟨D,d,g⟩ := getTot n
  obtain ⟨f,h,e⟩ := getQTR (corona H)
  have a : quasi (corona H) ≤ weight (liftColors D) := min_le (liftValid d)
  rw [liftWeight,g] at a
  exact le_antisymm a ((coronaLower n h).trans_eq e)

end
end Roman

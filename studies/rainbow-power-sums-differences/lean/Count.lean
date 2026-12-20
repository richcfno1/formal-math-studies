import Fresh

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {m r : ℕ}

abbrev Branches (m r : ℕ) :=
  (Closed m (r+1) × Fin r) ⊕ OpenEnd m (r+1) ⊕ (Closed m r × Fin (r+1))

def branch : Branches m r → OpenEnd (m+1) (r+1) :=
  Sum.elim restart (Sum.elim extend fresh)

theorem branch_injective : Injective (branch (m:=m) (r:=r)) := by
  rintro (a|v|p) (b|w|q) h
  · exact congrArg Sum.inl (restart_injective h)
  · exact (restart_ne_extend a w h).elim
  · exact (restart_old a ((show restart a = fresh q from h).symm ▸ fresh_new q)).elim
  · exact (restart_ne_extend b v h.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inl (extend_injective h))
  · exact (extend_old v ((show extend v = fresh q from h).symm ▸ fresh_new q)).elim
  · exact (restart_old b ((show fresh p = restart b from h) ▸ fresh_new p)).elim
  · exact (extend_old w ((show fresh p = extend w from h) ▸ fresh_new p)).elim
  · exact congrArg Sum.inr (congrArg Sum.inr (fresh_injective h))

theorem branch_surjective : Surjective (branch (m:=m) (r:=r)) := by
  intro u
  by_cases hn : New u
  · obtain ⟨p,hp⟩ := new_is_fresh u hn
    exact ⟨.inr (.inr p),hp⟩
  unfold New at hn
  push Not at hn
  obtain ⟨j,hj,he⟩ := hn
  have hf := prefix_full hj he.symm
  let v := front u.val hf
  have ho (i : ℕ) (hi : i ≤ m) : v.w i = u.val.w i := prefix_old hi
  by_cases hv : v.w m=v.w 0
  · have hu : u.val.w (m+1) ≠ v.w 0 := by rw [ho 0 (Nat.zero_le _)];exact u.property
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hu
    refine ⟨.inl (⟨v,hv⟩,i),Subtype.ext ?_⟩
    simp only [branch,Sum.elim_inl,restart]
    exact snoc_eq ho hi
  · have hu : v.w m = u.val.w (m+1) := by
      have ht := u.val.edge m (by omega)
      rw [← ho m le_rfl,← ho 0 (Nat.zero_le _)] at ht
      exact ht.resolve_right (fun h => h.elim
        (fun e => u.property (e.trans (ho 0 (Nat.zero_le _)))) hv)
    refine ⟨.inr (.inl ⟨v,hv⟩),Subtype.ext ?_⟩
    simp only [branch,Sum.elim_inr,Sum.elim_inl,extend]
    exact snoc_eq ho hu

theorem step_open (m r : ℕ) :
    B (m+1) (r+1) = A m (r+1)*r + B m (r+1) + A m r*(r+1) := by
  have e : Branches m r ≃ OpenEnd (m+1) (r+1) :=
    Equiv.ofBijective _ ⟨branch_injective,branch_surjective⟩
  have h := Fintype.card_congr e
  unfold Branches at h
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,← add_assoc] at h
  exact h.symm

/-- First and second components count paths ending at the initial colour and elsewhere. -/
def totals : ℕ → ℕ → ℕ × ℕ
  | 0,r => (if r=1 then 1 else 0,0)
  | _+1,0 => (0,0)
  | m+1,r+1 =>
    let (a,b) := totals m (r+1)
    (a+b,a*r+b+(totals m r).1*(r+1))

theorem totals_correct (m r : ℕ) : totals m r = (A m r,B m r) := by
  induction m generalizing r with
  | zero => rw [totals,initial_closed,initial_open]
  | succ m ih =>
    cases r with
    | zero => rw [totals,no_colours,no_open]
    | succ r => rw [totals,ih,ih,step_closed,step_open]

theorem enumerate [NeZero n] [Fact (1<n)] (hr : 3 ≤ r) :
    Fintype.card (Colourings n r) =
      (totals (last n) r).1 + (totals (last n) r).2 := by
  rw [totals_correct]
  exact count_plus hr

end Rainbow

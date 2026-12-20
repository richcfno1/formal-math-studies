import Snoc

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {m r : ℕ}

def fresh (p : Closed m r × Fin (r+1)) : OpenEnd (m+1) (r+1) :=
  ⟨snoc p.1.val p.2.succAbove p.2 (fun _ h => Fin.exists_succAbove_eq h)
    (Or.inr (Or.inr (congrArg _ p.1.property))),by simp [snoc,Ne.symm (Fin.succAbove_ne p.2 (p.1.val.w 0))]⟩

def restart (p : Closed m (r+1) × Fin r) : OpenEnd (m+1) (r+1) :=
  ⟨snoc p.1.val id ((p.1.val.w 0).succAbove p.2) (fun b _ => ⟨b,rfl⟩)
    (Or.inr (Or.inr p.1.property)),by simp [snoc,Fin.succAbove_ne]⟩

def extend (v : OpenEnd m r) : OpenEnd (m+1) r :=
  ⟨snoc v.val id (v.val.w m) (fun b _ => ⟨b,rfl⟩)
    (Or.inl rfl),by simp [snoc,v.property]⟩

theorem fresh_injective : Injective (fresh (m:=m) (r:=r)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have he := congrArg Subtype.val h
  simp only [fresh] at he
  have hb := snoc_last_eq he
  subst b
  exact Prod.ext (Subtype.ext (snoc_injective Fin.succAbove_right_injective he)) rfl

theorem restart_injective : Injective (restart (m:=m) (r:=r)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have he := congrArg Subtype.val h
  simp only [restart] at he
  have hu : u=v := Subtype.ext (snoc_injective injective_id he)
  subst v
  exact Prod.ext rfl (Fin.succAbove_right_injective (snoc_last_eq he))

theorem extend_injective : Injective (extend (m:=m) (r:=r)) := by
  intro u v h
  have he := congrArg Subtype.val h
  simp only [extend] at he
  exact Subtype.ext (snoc_injective injective_id he)

def New (v : OpenEnd (m+1) r) : Prop := ∀ i, i ≤ m → v.val.w i ≠ v.val.w (m+1)

theorem fresh_new (p : Closed m r × Fin (r+1)) : New (fresh p) := by
  intro i hi
  simp [fresh,snoc,show i ≠ m+1 by omega,Fin.succAbove_ne]

theorem restart_old (p : Closed m (r+1) × Fin r) : ¬ New (restart p) := by
  intro h
  obtain ⟨i,hi,he⟩ := p.1.val.full ((p.1.val.w 0).succAbove p.2)
  have := h i hi
  simp [restart,snoc,show i ≠ m+1 by omega,he] at this

theorem extend_old (v : OpenEnd m r) : ¬ New (extend v) := by
  intro h
  have := h m le_rfl
  simp [extend,snoc] at this

theorem restart_ne_extend (p : Closed m (r+1) × Fin r) (v : OpenEnd m (r+1)) :
    restart p ≠ extend v := by
  intro h
  have he := congrArg Subtype.val h
  simp only [restart,extend] at he
  have hx := snoc_injective injective_id he
  exact v.property (hx ▸ p.1.property)

theorem new_is_fresh (v : OpenEnd (m+1) (r+1)) (hn : New v) :
    ∃ p, fresh p=v := by
  let a := v.val.w (m+1)
  have hx (i : ℕ) : ∃ j, a.succAbove j = v.val.w (min i m) :=
    Fin.exists_succAbove_eq (hn _ (min_le_right i m))
  choose f hf using hx
  have he (i : ℕ) (hi : i ≤ m) : a.succAbove (f i) = v.val.w i := by
    simpa only [min_eq_left hi] using hf i
  have hs : Covers f m := by
    intro j
    obtain ⟨i,hi,ha⟩ := v.val.full (a.succAbove j)
    have hu : i ≠ m+1 := by
      rintro rfl
      exact Fin.succAbove_ne a j ha.symm
    exact ⟨i,by omega,Fin.succAbove_right_injective ((he i (by omega)).trans ha)⟩
  have ha : Allowed f m := by
    intro i hi
    have ht := v.val.edge i (by omega)
    rw [← he i hi.le,← he (i+1) hi,← he 0 (Nat.zero_le _)] at ht
    simpa only [Repeat,Fin.succAbove_right_inj] using ht
  have hc : f m=f 0 := by
    have ht := v.val.edge m (by omega)
    have hh := (ht.resolve_left (hn m le_rfl)).resolve_left v.property
    exact Fin.succAbove_right_injective ((he m le_rfl).trans
      (hh.trans (he 0 (Nat.zero_le _)).symm))
  let u : Closed m r := ⟨unrestricted f m hs ha,by
    rw [unrestricted_get le_rfl,unrestricted_get (Nat.zero_le _),hc]⟩
  refine ⟨(u,a),Subtype.ext ?_⟩
  simp only [fresh]
  apply snoc_eq _ rfl
  intro i hi
  simp only [u,unrestricted_get hi,he i hi]

end Rainbow

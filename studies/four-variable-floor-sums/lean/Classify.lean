import Shape

namespace Floors

def Box (m : ℤ) (A : List ℤ) : Prop :=
  A.length = 5 ∧ ∀ x ∈ A, 0 ≤ x ∧ x ≤ m

def side (m : ℤ) (A : List ℤ) : Prop :=
  (∀ x ∈ A, m/3 ≤ x ∧ x ≤ m/3+1) ∧ totals m (m/3) A.sum

def optimal (m : ℤ) (A : List ℤ) : Prop :=
  if m ≤ 2 then 0 ∈ A ∨ m ∈ A else side m A ∨ side m (A.map (m-·))

variable {m : ℤ} {A : List ℤ}

theorem sort_box (h : Box m A) :
    ∃ a b c d e : ℤ, [a,b,c,d,e].Perm A ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e ≤ m := by
  obtain ⟨a,b,c,d,e,p,hab,hbc,hcd,hde⟩ := sort_five A h.1
  exact ⟨a,b,c,d,e,p,(h.2 _ <| p.mem_iff.mp (by simp : a ∈ [a,b,c,d,e])).1,
    hab,hbc,hcd,hde,(h.2 _ <| p.mem_iff.mp (by simp : e ∈ [a,b,c,d,e])).2⟩

theorem orient (h : Box m A) :
    Box m (A.map (m-·)) ∧ (A.map (m-·)).sum + A.sum = 5*m := by
  obtain ⟨a,b,c,d,e,p,_⟩ := sort_box h
  refine ⟨⟨by simp [h.1], ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := h.2 y hy
    omega
  rw [← p.sum_eq, ← (p.map (m-·)).sum_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem side_perm {A C : List ℤ} (p : A.Perm C) : side m A ↔ side m C := by
  unfold side
  simp only [p.mem_iff,p.sum_eq]

theorem side_value (hm : 3 ≤ m) (h : Box m A) (s : side m A) :
    E m A = B m := by
  obtain ⟨a,b,c,d,e,p,_,hab,hbc,hcd,hde,_⟩ := sort_box h
  rw [← perm m p]
  obtain ⟨hs,ht⟩ := (side_perm p).mpr s
  simp only [List.sum_cons,List.sum_nil] at ht
  exact exact_shapes (hs a (by simp)).1 hab hbc hcd hde (hs e (by simp)).2
    (by omega) (by omega) ht

theorem side_forced (hm : 3 ≤ m) (h : Box m A)
    (ht : 2*A.sum ≤ 5*m) (hx : B m ≤ E m A) : side m A := by
  obtain ⟨a,b,c,d,e,p,ha,hab,hbc,hcd,hde,he⟩ := sort_box h
  rw [← p.sum_eq] at ht
  rw [← perm m p] at hx
  rw [← side_perm p]
  simp only [List.sum_cons,List.sum_nil] at ht
  have box := slope_box (b:=b) (c:=c) (d:=d) (show 0 < m by omega) ha he (by omega)
  have g := B_cases (m:=m) (q:=m/3) (by omega) (by omega) (by omega)
  obtain ⟨hh,r⟩ := narrow (q:=m/3) (by omega) hab hbc hcd hde (by omega)
    (t:=a+(b+(c+(d+(e+0))))) (by omega) ht (by omega) (by omega) (by omega) hx
  refine ⟨?_, by simpa only [List.sum_cons,List.sum_nil]⟩
  simp
  omega

theorem boundary (hm : 0 < m) (h : Box m A) (e : 0 ∈ A ∨ m ∈ A) : E m A = 0 := by
  rcases e with e|e
  · rw [perm _ (List.perm_cons_erase e), E, diff, add_zero, sub_self, neg_zero]
  have hlen := (List.perm_cons_erase e).length_eq
  rw [h.1,List.length_cons] at hlen
  rw [perm _ (List.perm_cons_erase e), E, diff, diff_period m hm _ (by omega), sub_self,
    neg_zero]

theorem small (hm : 0 < m) (h : Box m A) (h2 : m ≤ 2) :
    (B m ≤ E m A ↔ 0 ∈ A ∨ m ∈ A) ∧ (0 ∈ A ∨ m ∈ A → E m A = B m) := by
  have b : B m = 0 := by unfold B; split <;> omega
  rw [b]
  refine ⟨⟨?_, fun e => (boundary hm h e).ge⟩, fun e => boundary hm h e⟩
  intro hx
  by_contra! hn
  obtain ⟨a,b,c,d,e,p,ha,hab,hbc,hcd,hde,he⟩ := sort_box h
  have h1 : a ≠ 0 := fun eq => hn.1 (p.mem_iff.mp (by simp [eq]))
  have h3 : e ≠ m := fun eq => hn.2 (p.mem_iff.mp (by simp [eq]))
  rw [← perm m p] at hx
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :
    m=2 ∧ a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 := by omega
  exact (by decide : ¬0 ≤ E 2 [1,1,1,1,1]) hx

theorem classify (hm : 0 < m) (h : Box m A) :
    (B m ≤ E m A ↔ optimal m A) ∧ (optimal m A → E m A = B m) := by
  unfold optimal
  split
  · exact small hm h (by omega)
  have ref := reflect m hm A (by rw [h.1]; decide)
  obtain ⟨hr,ht⟩ := orient h
  have val : side m A ∨ side m (A.map (m-·)) → E m A = B m := by
    rintro (s|s)
    · exact side_value (by omega) h s
    rw [← ref]
    exact side_value (by omega) hr s
  refine ⟨⟨?_, fun s => (val s).ge⟩, val⟩
  intro hx
  by_cases t : 2*A.sum ≤ 5*m
  · exact Or.inl (side_forced (by omega) h t hx)
  exact Or.inr (side_forced (by omega) hr (by omega) (by omega))

theorem maximum (hm : 0 < m) (h : Box m A) : E m A ≤ B m ∧ (E m A = B m ↔ optimal m A) := by
  obtain ⟨g,f⟩ := classify hm h
  have w := fun hx => f (g.mp hx)
  exact ⟨by omega, ⟨fun hx => g.mp hx.ge,f⟩⟩

end Floors

import Coordinates
import Classification

namespace PassThreshold
noncomputable section
open scoped Classical

variable {m n a b t : ℕ} {X Y : List ℕ} {p q : Bool}

variable {g : List ℕ → Prop} {L R : List ℕ}

/-- Along a coordinate line, test the two points of xor zero and one. -/
def Paired (n : ℕ) (g : List ℕ → Prop) : Prop :=
  ∀ L R : List ℕ, (L ++ R).length + 1 = n →
    let b := nim (L ++ R)
    g (row L R b) ↔ g (row L R (b ^^^ 1))

def Marked (g : List ℕ → Prop) (X : List ℕ) (p : Bool) : Prop :=
  (nim X = 0 ∧ ¬(p = true ∧ g X)) ∨ (nim X = 1 ∧ p = true ∧ g X)

def Exact (n : ℕ) (g : List ℕ → Prop) : Prop :=
  ∀ X : List ℕ, X.length = n → ∀ p, Lost g X p ↔ Marked g X p

theorem row_mark : Marked g (row L R a) p ↔
    (a = nim (L ++ R) ∧ ¬(p = true ∧ g (row L R (nim (L ++ R))))) ∨
    (a = nim (L ++ R) ^^^ 1 ∧ p = true ∧ g (row L R (nim (L ++ R) ^^^ 1))) := by
  unfold Marked
  rw [row_nim, xor_eq, xor_eq, Nat.zero_xor, Nat.xor_comm 1]
  constructor <;> rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
  · exact .inl ⟨rfl,h⟩
  · exact .inr ⟨rfl,h⟩
  · exact .inl ⟨rfl,h⟩
  · exact .inr ⟨rfl,h⟩

theorem row_unique (d : Paired n g) (len : (L ++ R).length + 1 = n) (p : Bool) :
    ∃ w, w ≤ nim (L ++ R) + 1 ∧ ∀ a, Marked g (row L R a) p ↔ a = w := by
  have h : g (row L R (nim (L ++ R))) ↔
      g (row L R (nim (L ++ R) ^^^ 1)) := d L R len
  by_cases e : p = true ∧ g (row L R (nim (L ++ R)))
  · refine ⟨nim (L ++ R) ^^^ 1, xor_le _ _, fun a => ?_⟩
    rw [row_mark, ← h]
    simp [e.1,e.2]
  · refine ⟨nim (L ++ R), by omega, fun a => ?_⟩
    rw [row_mark, ← h]
    simp only [← and_assoc]
    grind

theorem independent (d : Paired n g) (len : X.length = n)
    (v : Legal g X p Y q) (u : Marked g X p) (w : Marked g Y q) : False := by
  rcases v with ⟨c,rfl⟩ | ⟨rfl,rfl,rfl,e⟩
  · obtain ⟨L,R,a,b,lt,rfl,rfl⟩ := c.rows
    obtain ⟨t,_,h⟩ := row_unique d (row_len.symm.trans len) q
    have := (h _).mp u
    have := (h _).mp w
    omega
  · simp [Marked,e] at u w
    omega

theorem has_target (d : Paired n g) (len : X.length = n)
    (u : ¬ Marked g X p) : ∃ Y q, Legal g X p Y q ∧ Marked g Y q := by
  by_cases z : nim X = 0
  · have e : p = true ∧ g X := Classical.byContradiction (fun h => u (.inl ⟨z,h⟩))
    exact ⟨X, false, .inr ⟨e.1, rfl, rfl, e.2⟩, .inl ⟨z,by simp⟩⟩
  obtain ⟨Y,c,y⟩ := reach X 0 (by omega)
  obtain ⟨L,R,a,b,lt,rfl,rfl⟩ := c.rows
  obtain ⟨t,le,h⟩ := row_unique d (row_len.symm.trans len) p
  rw [row_nim, xor_eq, Nat.zero_xor] at y
  have ne := mt (h a).mpr u
  exact ⟨_, p, .inl ⟨row_cut L R (show t < a by omega), rfl⟩, (h _).mpr rfl⟩

theorem paired_exact (d : Paired n g) : Exact n g := by
  intro X len p
  induction h : X.sum + p.toNat using Nat.strongRecOn generalizing X p with
  | ind k ih =>
    rw [Lost_iff]
    constructor
    · intro hp
      apply Classical.byContradiction
      intro hneg
      obtain ⟨Y, q, v, hy⟩ := has_target d len hneg
      exact hp Y q v ((ih _ (h ▸ v.lt) Y (v.len.trans len) q rfl).mpr hy)
    · intro hpred Y q v hp
      exact independent d len v hpred ((ih _ (h ▸ v.lt) Y (v.len.trans len) q rfl).mp hp)

theorem far {T : List ℕ} (h : T.sum + 1 < a) (v : nim Y = a ^^^ nim T)
    (q : Bool) : ¬ Marked g Y q := by
  have := nim_le T
  have := xor_le 1 (nim T)
  unfold Marked
  rw [v, xor_eq, xor_eq, Nat.zero_xor]
  rintro (⟨e,_⟩ | ⟨e,_⟩) <;> omega

theorem exact_paired (ok : Exact n g) : Paired n g := by
  intro L R len b
  have hl (a : ℕ) : (row L R a).length = n := row_len.trans len
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    let A := (L ++ R).sum + 2
    have big : (L ++ R).sum + 1 < A := by unfold A; omega
    have hp : Lost g (row L R A) true := by
      rw [Lost_iff]
      intro Y q v hy
      have f := (ok Y (v.len.trans (hl A)) q).mp hy
      rcases v with ⟨c,rfl⟩ | ⟨_,rfl,rfl,_⟩
      · rcases c.from_row with ⟨u,_,rfl⟩ | ⟨T,t,e⟩
        · rcases row_mark.mp f with ⟨_,d⟩ | ⟨_,_,d⟩
          · exact d ⟨rfl,yes⟩
          · exact no d
        · exact far (T := T) (by omega) e true f
      · exact far big row_nim false f
    exact far big row_nim true ((ok _ (hl A) true).mp hp)
  · intro yes
    apply Classical.byContradiction
    intro no
    have hb : Lost g (row L R b) true :=
      (ok _ (hl b) true).mpr (row_mark.mpr (.inl ⟨rfl, fun e => no e.2⟩))
    have hc : Lost g (row L R (b ^^^ 1)) true :=
      (ok _ (hl _) true).mpr (row_mark.mpr (.inr ⟨rfl,rfl,yes⟩))
    by_cases lt : b < b ^^^ 1
    · exact Lost_iff.mp hc _ _ (.inl ⟨row_cut L R lt,rfl⟩) hb
    have t := toggle b
    have lt' : b ^^^ 1 < b := by split at t <;> omega
    exact Lost_iff.mp hb _ _ (.inl ⟨row_cut L R lt',rfl⟩) hc

theorem arbitrary_gate : Exact n g ↔ Paired n g :=
  ⟨exact_paired, paired_exact⟩

theorem specialize (hm : 0 < m) : Exact n (gate m) ↔ Valid n m := by
  have h (X : List ℕ) (p : Bool) : Marked (gate m) X p ↔ Predict m X p := by
    unfold Predict Marked gate
    cases p <;> simp <;> omega
  simp only [Exact, Valid, h, P]

/-- Any rule on the halved piles, with order and multiplicities retained. -/
theorem halved (h : List ℕ → Prop) (n : ℕ) :
    Exact n (fun X => h (X.map (· / 2))) := by
  rw [arbitrary_gate]
  intro L R _ b
  have d : (b ^^^ 1) / 2 = b / 2 := by rw [Nat.xor_div_two]; simp
  simp [row, d]

def height (m : ℕ) (X : List ℕ) : Prop :=
  ∃ a ∈ X, m ≤ a

theorem maximum_pile (hn : 2 ≤ n) (hm : 0 < m) :
    Exact n (height m) ↔ m % 2 = 0 := by
  constructor
  · intro ok
    by_cases h : m % 2 = 0
    · exact h
    let Z := List.replicate (n-2) (0 : ℕ)
    let R := (m-1) :: Z
    have nz : nim Z = 0 := (zeros _).2
    have u : nim R = m-1 := by simp [R,nim,nz]
    have eq : nim R ^^^ 1 = m := by rw [u,toggle]; split <;> omega
    have d := exact_paired ok [] R (by simp [R,Z]; omega)
    change height m (nim R :: R) ↔ height m ((nim R ^^^ 1) :: R) at d
    rw [eq, u] at d
    obtain ⟨a,mem,l⟩ := d.mpr ⟨m,by simp,Nat.le_refl _⟩
    simp [R,Z] at mem
    omega
  · intro h
    have eq : height m = fun X => height (m/2) (X.map (· / 2)) := by
      funext X
      apply propext
      constructor
      · rintro ⟨a,mem,l⟩
        exact ⟨_, List.mem_map.mpr ⟨a,mem,rfl⟩, by omega⟩
      · rintro ⟨a,mem,l⟩
        obtain ⟨b,inX,rfl⟩ := List.mem_map.mp mem
        exact ⟨b,inX,by omega⟩
    rw [eq]
    exact halved _ _

end
end PassThreshold

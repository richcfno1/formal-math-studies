import PathCap

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {n m r : ℕ}

structure Word (m r : ℕ) where
  w : ℕ → Fin r
  full : Covers w m
  edge : Allowed w m
  tail : ∀ i, m < i → w i = w 0

theorem Word.ext {v w : Word m r} (h : ∀ i, i ≤ m → v.w i = w.w i) : v=w := by
  have he : v.w=w.w := by
    funext i
    rcases le_or_gt i m with hi|hi
    · exact h i hi
    rw [v.tail i hi,w.tail i hi,h 0 (Nat.zero_le _)]
  cases v;cases w;congr

instance wordFintype (m r : ℕ) : Fintype (Word m r) :=
  Fintype.ofInjective (fun v i => v.w (i:Fin (m+1)))
    (fun _ _ h => Word.ext fun i hi => congrFun h ⟨i,by omega⟩)

abbrev Closed (m r : ℕ) := {v : Word m r // v.w m = v.w 0}
abbrev OpenEnd (m r : ℕ) := {v : Word m r // v.w m ≠ v.w 0}

def A (m r : ℕ) := Fintype.card (Closed m r)
def B (m r : ℕ) := Fintype.card (OpenEnd m r)

theorem word_count (m r : ℕ) : Fintype.card (Word m r) = A m r + B m r := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun v : Word m r => v.w m=v.w 0))
  rw [Fintype.card_sum] at h
  exact h.symm

def unrestricted (w : ℕ → Fin r) (m : ℕ) (hs : Covers w m) (ha : Allowed w m) :
    Word m r where
  w i := if i ≤ m then w i else w 0
  full a := by
    obtain ⟨i,hi,h⟩ := hs a
    exact ⟨i,hi,by simp [hi,h]⟩
  edge i hi := by
    simp only [ite_eq_left hi.le,ite_eq_left (show i+1≤m by omega),ite_eq_left (Nat.zero_le m)]
    exact ha i hi
  tail i hi := by simp [hi.not_ge]

theorem unrestricted_get {w : ℕ → Fin r} {hs : Covers w m} {ha : Allowed w m}
    {i : ℕ} (hi : i ≤ m) : (unrestricted w m hs ha).w i = w i := ite_eq_left hi

abbrev Colourings (n r : ℕ) :=
  {c : ZMod n → Fin r // Surjective c ∧ Free (plus n) c}

def liftWord [NeZero n] (v : Word (last n) r) : Colourings n r :=
  ⟨v.w ∘ foldIndex,v.full.fold,v.edge.fold⟩

theorem liftWord_bijective [NeZero n] [Fact (1<n)] (hr : 3≤r) :
    Bijective (liftWord (n:=n) (r:=r)) := by
  constructor
  · intro u v h
    apply Word.ext
    intro i hi
    have he := congrFun (congrArg Subtype.val h) (-(i:ZMod n))
    change u.w (foldIndex (-(i:ZMod n))) = v.w (foldIndex (-(i:ZMod n))) at he
    rwa [fold_neg hi] at he
  · rintro ⟨c,hs,hf⟩
    obtain ⟨w,h,ha,rfl⟩ := (path_form hs hr).mp hf
    refine ⟨unrestricted w _ h ha,Subtype.ext (funext ?_)⟩
    intro x
    exact unrestricted_get (hs:=h) (ha:=ha) (fold_le x)

theorem count_plus [NeZero n] [Fact (1<n)] (hr : 3≤r) :
    Fintype.card (Colourings n r) = A (last n) r + B (last n) r := by
  rw [← word_count]
  exact (Fintype.card_congr (Equiv.ofBijective _ (liftWord_bijective hr))).symm

theorem initial_open (r : ℕ) : B 0 r = 0 := by
  have : IsEmpty (OpenEnd 0 r) := ⟨fun v => v.property rfl⟩
  exact Fintype.card_eq_zero

theorem no_colours (m : ℕ) : A m 0 = 0 := by
  have : IsEmpty (Closed m 0) := ⟨fun v => Fin.elim0 (v.val.w 0)⟩
  exact Fintype.card_eq_zero

theorem no_open (m : ℕ) : B m 0 = 0 := by
  have : IsEmpty (OpenEnd m 0) := ⟨fun v => Fin.elim0 (v.val.w 0)⟩
  exact Fintype.card_eq_zero

theorem initial_closed (r : ℕ) : A 0 r = if r=1 then 1 else 0 := by
  split
  · subst r
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨⟨⟨fun _ => 0,fun _ => ⟨0,le_rfl,Subsingleton.elim ..⟩,
      fun _ h => by omega,fun _ _ => rfl⟩,rfl⟩,
      fun _ => Subtype.ext (Word.ext fun _ _ => Subsingleton.elim ..)⟩
  · have : IsEmpty (Closed 0 r) := by
      constructor
      intro v
      have hu := cap_bound v.val.edge v.val.full
      have hv := (v.val.w 0).isLt
      unfold cap at hu
      omega
    exact Fintype.card_eq_zero

end Rainbow

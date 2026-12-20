import Words

noncomputable section
namespace Rainbow
open scoped Classical
open Function


variable {m r s : ℕ}

def snoc (v : Word m r) (f : Fin r → Fin s) (a : Fin s)
    (hf : ∀ b, b ≠ a → ∃ j, f j=b) (ha : Repeat (f (v.w m)) a (f (v.w 0))) :
    Word (m+1) s where
  w i := if i=m+1 then a else f (v.w i)
  full b := by
    by_cases hb : b=a
    · exact ⟨m+1,le_rfl,by simp [hb]⟩
    obtain ⟨j,hj⟩ := hf b hb
    obtain ⟨i,hi,he⟩ := v.full j
    exact ⟨i,by omega,by simp [show i≠m+1 by omega,he,hj]⟩
  edge i hi := by
    by_cases he : i=m
    · subst i;simpa
    simpa [show i≠m+1 by omega,he] using (v.edge i (by omega)).map f
  tail i hi := by simp [show i≠m+1 by omega,v.tail i (by omega)]

theorem snoc_old {v : Word m r} {f : Fin r → Fin s} {a : Fin s} {hf ha}
    {i : ℕ} (hi : i ≤ m) : (snoc v f a hf ha).w i = f (v.w i) :=
  ite_eq_right (by omega)

theorem snoc_end {v : Word m r} {f : Fin r → Fin s} {a : Fin s} {hf ha} :
    (snoc v f a hf ha).w (m+1) = a := ite_eq_left rfl

theorem snoc_eq {v : Word m r} {f : Fin r → Fin s} {a : Fin s} {hf ha}
    {u : Word (m+1) s} (hold : ∀ i, i ≤ m → f (v.w i) = u.w i) (he : a=u.w (m+1)) :
    snoc v f a hf ha = u := by
  apply Word.ext
  intro i hi
  rcases (show i≤m ∨ i=m+1 by omega) with h|rfl
  · rw [snoc_old h,hold i h]
  exact snoc_end.trans he

theorem snoc_injective {v u : Word m r} {f : Fin r → Fin s} {a b : Fin s} {hf ha hg hb}
    (hi : Injective f) (he : snoc v f a hf ha = snoc u f b hg hb) : v=u := by
  apply Word.ext
  intro i h
  apply hi
  have := congrArg (fun w : Word (m+1) s => w.w i) he
  simpa only [snoc_old h] using this

theorem snoc_last_eq {v : Word m r} {u : Word m s} {t : ℕ}
    {f : Fin r → Fin t} {g : Fin s → Fin t} {a b : Fin t} {hf ha hg hb}
    (he : snoc v f a hf ha = snoc u g b hg hb) : a=b := by
  simpa only [snoc_end] using congrArg (fun w : Word (m+1) t => w.w (m+1)) he

def front (u : Word (m+1) r) (h : Covers u.w m) : Word m r :=
  unrestricted u.w m h (fun i hi => u.edge i (by omega))

theorem prefix_old {u : Word (m+1) r} {h : Covers u.w m} {i} (hi : i ≤ m) :
    (front u h).w i=u.w i := ite_eq_left hi

theorem prefix_full {u : Word (m+1) r} {j : ℕ} (hj : j ≤ m) (he : u.w (m+1)=u.w j) :
    Covers u.w m := by
  intro a
  obtain ⟨i,hi,ha⟩ := u.full a
  rcases (show i≤m ∨ i=m+1 by omega) with h|rfl
  · exact ⟨i,h,ha⟩
  exact ⟨j,hj,he.symm.trans ha⟩

def close (v : Word m r) : Closed (m+1) r :=
  ⟨snoc v id (v.w 0) (fun b _ => ⟨b,rfl⟩) (Or.inr (Or.inl rfl)),by
    simp [snoc]⟩

theorem close_bijective : Bijective (close (m:=m) (r:=r)) := by
  constructor
  · intro u v h
    have he := congrArg Subtype.val h
    simp only [close] at he
    exact snoc_injective injective_id he
  · rintro ⟨u,h⟩
    have hf := prefix_full (Nat.zero_le m) h
    refine ⟨front u hf,Subtype.ext ?_⟩
    simp only [close]
    apply snoc_eq
    · exact fun _ hi => prefix_old hi
    rw [prefix_old (Nat.zero_le m),h]

theorem step_closed (m r : ℕ) : A (m+1) r = A m r + B m r := by
  rw [← word_count]
  exact (Fintype.card_congr (Equiv.ofBijective _ close_bijective)).symm

end Rainbow

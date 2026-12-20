import Short

noncomputable section
namespace Kaprekar
open Finset


open List
variable {s a b c d : ℕ}

theorem slice0 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : c+d+b ≤ a) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=c) (y:=d) (z:=b) (w:=a-c-d-b)
    (p:=1) (q:=1) (r:=1) (m:=1) (d:=4) (e:=3) (f:=2)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  omega

theorem slice1 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : c+d ≤ a ∧ a ≤ c+d+b) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=c) (y:=d) (z:=a-c-d) (w:=c+d+b-a)
    (p:=1) (q:=1) (r:=1) (m:=2) (d:=4) (e:=3) (f:=2)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals omega

theorem slice2 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : c ≤ a ∧ a ≤ c+d ∧ c+d ≤ a+b) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=c) (y:=a-c) (z:=c+d-a) (w:=a+b-c-d)
    (p:=1) (q:=1) (r:=2) (m:=2) (d:=4) (e:=3) (f:=3)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    unfold branch
    left
    simp only [out,Triple.mk.injEq]
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals omega

theorem slice3 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : c ≤ a ∧ a+b ≤ c+d) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=c) (y:=a-c) (z:=b) (w:=c+d-a-b)
    (p:=1) (q:=1) (r:=2) (m:=3) (d:=4) (e:=3) (f:=3)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    unfold branch
    right; left
    simp only [out,Triple.mk.injEq]
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals omega

theorem slice4 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : a ≤ c ∧ c+d ≤ a+b) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=a) (y:=c-a) (z:=d) (w:=a+b-c-d)
    (p:=1) (q:=2) (r:=2) (m:=2) (d:=4) (e:=4) (f:=3)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    unfold branch
    right; right; left
    simp only [out,Triple.mk.injEq]
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals omega

theorem slice5 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : a ≤ c ∧ c ≤ a+b ∧ a+b ≤ c+d) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=a) (y:=c-a) (z:=a+b-c) (w:=c+d-a-b)
    (p:=1) (q:=2) (r:=2) (m:=3) (d:=4) (e:=4) (f:=3)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    unfold branch
    right; right; right; left
    simp only [out,Triple.mk.injEq]
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals omega

theorem slice6 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : a+b ≤ c ∧ c ≤ a+b+d) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=a) (y:=b) (z:=c-a-b) (w:=a+b+d-c)
    (p:=1) (q:=2) (r:=3) (m:=3) (d:=4) (e:=4) (f:=4)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    unfold branch
    right; right; right; right; left
    simp only [out,Triple.mk.injEq]
    subst d
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    simp
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  all_goals omega

theorem slice7 (hs : 0 < s) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (_hd : 0<d)
    (t : a+b+d ≤ c) :
    Cert ⟨s,a,b,d,c+s⟩ (F ⟨s,a,b,d,c+s⟩) := by
  apply certificate (x:=a) (y:=b) (z:=d) (w:=c-a-b-d)
    (p:=1) (q:=2) (r:=3) (m:=4) (d:=4) (e:=4) (f:=4)
    hs (by omega) rfl rfl rfl _ rfl
  · intro h₁ h₂ h₃ h₄
    simp only at h₄
    unfold branch
    right; right; right; right; right
    simp only [out,Triple.mk.injEq]
    subst d
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    simp
    omega
  simp only [strip,Index.down,append_assoc,← replicate_add]
  repeat' first | apply congrArg₂ (· ++ ·) | apply congrArg (fun n => replicate n _) | rfl
  omega

theorem certify {i : Index} (h : i.regular) : Cert i (F i) := by
  obtain ⟨s,a,b,d,m⟩ := i
  simp only [Index.regular] at h
  obtain ⟨hs,ha,hb,hd,_,v⟩ := h
  suffices ∀ k : ℕ, 0 < k → Cert ⟨s,a,b,d,k+s⟩ (F ⟨s,a,b,d,k+s⟩) by
    simpa [Nat.sub_add_cancel v.le] using this (m-s) (by omega)
  intro k hh
  rcases (show (k+d+b ≤ a) ∨
    (k+d ≤ a ∧ a ≤ k+d+b) ∨
    (k ≤ a ∧ a ≤ k+d ∧ k+d ≤ a+b) ∨
    (k ≤ a ∧ a+b ≤ k+d) ∨
    (a ≤ k ∧ k+d ≤ a+b) ∨
    (a ≤ k ∧ k ≤ a+b ∧ a+b ≤ k+d) ∨
    (a+b ≤ k ∧ k ≤ a+b+d) ∨
    (a+b+d ≤ k) by omega) with t|t|t|t|t|t|t|t
  · exact slice0 hs ha hb hh hd t
  · exact slice1 hs ha hb hh hd t
  · exact slice2 hs ha hb hh hd t
  · exact slice3 hs ha hb hh hd t
  · exact slice4 hs ha hb hh hd t
  · exact slice5 hs ha hb hh hd t
  · exact slice6 hs ha hb hh hd t
  · exact slice7 hs ha hb hh hd t

end Kaprekar

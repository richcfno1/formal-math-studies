import Grid

namespace Grid

def Mark (w : ℤ → Prop) (x y : ℤ) :=
  ((x+y)%4=1 ∧ (x%2=1 ↔ w ((x+y)/4))) ∨
  ((y-x)%4=2 ∧ (x%2=0 ↔ w ((y-x)/4)))

def Unique (A B C D : Prop) : Prop :=
  (A ∧ ¬B ∧ ¬C ∧ ¬D) ∨ (¬A ∧ B ∧ ¬C ∧ ¬D) ∨
  (¬A ∧ ¬B ∧ C ∧ ¬D) ∨ (¬A ∧ ¬B ∧ ¬C ∧ D)

theorem markA (w : ℤ → Prop) {x y : ℤ} (h : (x+y)%4=1) :
    Mark w x y ↔ (x%2=1 ↔ w ((x+y)/4)) := by
  simp [Mark,h,show (y-x)%4≠2 by omega]

theorem markB (w : ℤ → Prop) {x y : ℤ} (h : (y-x)%4=2) :
    Mark w x y ↔ (x%2=0 ↔ w ((y-x)/4)) := by
  simp [Mark,h,show (x+y)%4≠1 by omega]

theorem off (w : ℤ → Prop) {x y : ℤ} (h : (x+y)%4≠1) (k : (y-x)%4≠2) :
    ¬ Mark w x y := by
  simp [Mark,h,k]

theorem plane (w : ℤ → Prop) (x y : ℤ) :
    Unique (Mark w (x-1) y) (Mark w (x+1) y) (Mark w x (y-1)) (Mark w x (y+1)) := by
  unfold Unique
  rcases (show (x+y)%4=0 ∨ (x+y)%4=2 ∨ (y-x)%4=1 ∨ (y-x)%4=3 by omega) with h|h|h|h
  · simp only [show Mark w (x-1) y ↔ False from iff_false_intro (off w (by omega) (by omega)),
      show Mark w x (y-1) ↔ False from iff_false_intro (off w (by omega) (by omega)),
      markA w (x:=x+1) (y:=y) (by omega), markA w (x:=x) (y:=y+1) (by omega),
      show x+1+y=x+(y+1) by omega]
    by_cases h : w ((x+(y+1))/4) <;> simp [h] <;> omega
  · simp only [show Mark w (x+1) y ↔ False from iff_false_intro (off w (by omega) (by omega)),
      show Mark w x (y+1) ↔ False from iff_false_intro (off w (by omega) (by omega)),
      markA w (x:=x-1) (y:=y) (by omega), markA w (x:=x) (y:=y-1) (by omega),
      show x-1+y=x+(y-1) by omega]
    by_cases h : w ((x+(y-1))/4) <;> simp [h] <;> omega
  · simp only [show Mark w (x+1) y ↔ False from iff_false_intro (off w (by omega) (by omega)),
      show Mark w x (y-1) ↔ False from iff_false_intro (off w (by omega) (by omega)),
      markB w (x:=x-1) (y:=y) (by omega), markB w (x:=x) (y:=y+1) (by omega),
      show y-(x-1)=y+1-x by omega]
    by_cases h : w ((y+1-x)/4) <;> simp [h] <;> omega
  · simp only [show Mark w (x-1) y ↔ False from iff_false_intro (off w (by omega) (by omega)),
      show Mark w x (y+1) ↔ False from iff_false_intro (off w (by omega) (by omega)),
      markB w (x:=x+1) (y:=y) (by omega), markB w (x:=x) (y:=y-1) (by omega),
      show y-(x+1)=y-1-x by omega]
    by_cases h : w ((y-1-x)/4) <;> simp [h] <;> omega

theorem exists_mark (w : ℤ → Prop) (x y : ℤ) :
    ∃ a b, Step x y a b ∧ Mark w a b := by
  rcases plane w x y with h|h|h|h
  · exact ⟨x-1,y,Or.inr ⟨rfl,Or.inr rfl⟩,h.1⟩
  · exact ⟨x+1,y,Or.inr ⟨rfl,Or.inl rfl⟩,h.2.1⟩
  · exact ⟨x,y-1,Or.inl ⟨rfl,Or.inr rfl⟩,h.2.2.1⟩
  · exact ⟨x,y+1,Or.inl ⟨rfl,Or.inl rfl⟩,h.2.2.2⟩

theorem one_mark (w : ℤ → Prop) {x y a b u v : ℤ} (p : Step x y a b) (q : Step x y u v)
    (h : Mark w a b) (k : Mark w u v) : a=u ∧ b=v := by
  have t := plane w x y
  grind [Step,Unique]

end Grid

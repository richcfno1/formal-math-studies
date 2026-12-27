import Intervals

/-! The joint set of prevalence and all standardized loadings is closed
under coordinatewise median, even when the three prevalences differ. -/

noncomputable section
namespace Panel
open Finset

variable {ι : Type}

def mid (x y z : ℝ) := max (min x y) (max (min x z) (min y z))

def Vote (A B C : Prop) := (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)

theorem vote_meet {A B C D E F : Prop} (h : Vote A B C) (g : Vote D E F) :
    (A ∧ D) ∨ (B ∧ E) ∨ (C ∧ F) := by
  unfold Vote at h g
  rcases h with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rcases g with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
    first | exact .inl ⟨by assumption,by assumption⟩
          | exact .inr (.inl ⟨by assumption,by assumption⟩)
          | exact .inr (.inr ⟨by assumption,by assumption⟩)

theorem vote_map {A B C D E F : Prop} (h : Vote A B C)
    (a : A → D) (b : B → E) (c : C → F) : Vote D E F := by
  rcases h with ⟨x,y⟩|⟨x,z⟩|⟨y,z⟩
  · exact .inl ⟨a x,b y⟩
  · exact .inr (.inl ⟨a x,c z⟩)
  · exact .inr (.inr ⟨b y,c z⟩)

theorem mid_ge {x y z w : ℝ} : w ≤ mid x y z ↔ Vote (w ≤ x) (w ≤ y) (w ≤ z) := by
  simp only [mid,le_max_iff,le_min_iff,Vote]

theorem mid_le {x y z w : ℝ} : mid x y z ≤ w ↔ Vote (x ≤ w) (y ≤ w) (z ≤ w) := by
  simp only [mid,max_le_iff,min_le_iff,Vote]
  constructor
  · rintro ⟨a,b,c⟩
    rcases a with a|a
    · exact c.imp (fun h => ⟨a,h⟩) (fun h => .inl ⟨a,h⟩)
    · rcases b with b|b
      · exact .inl ⟨b,a⟩
      · exact .inr (.inr ⟨a,b⟩)
  · rintro (⟨a,b⟩|⟨a,c⟩|⟨b,c⟩)
    · exact ⟨.inl a,.inl a,.inl b⟩
    · exact ⟨.inl a,.inl a,.inr c⟩
    · exact ⟨.inr b,.inr c,.inl b⟩

theorem mid_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < mid x y z :=
  (lt_min hx hy).trans_le (le_max_left _ _)

theorem inside_mid {x y z : ℝ} (hx : Inside x) (hy : Inside y) (hz : Inside z) :
    Inside (mid x y z) :=
  ⟨mid_pos hx.1 hy.1,max_lt (lt_of_le_of_lt (min_le_left _ _) hx.2)
    (max_lt (lt_of_le_of_lt (min_le_right _ _) hz.2)
      (lt_of_le_of_lt (min_le_left _ _) hy.2))⟩

structure Profile (ι : Type) where
  p : ℝ
  x : ι → ℝ

def Admissible (B : Box ι) (v : Profile ι) :=
  Inside v.p ∧ (∀ i, 0 < v.x i) ∧ (∀ i, v.x i ≤ cap B v.p i) ∧ Between B (products v.x)

def center (u v w : Profile ι) : Profile ι :=
  ⟨mid u.p v.p w.p,fun i => mid (u.x i) (v.x i) (w.x i)⟩

variable {B : Box ι} {u v w : Profile ι}

theorem cap_mid (h : Regular B) (i : ι) {p q r x : ℝ} (hp : Inside p) (hq : Inside q)
    (hr : Inside r) (hx : 0 < x)
    (hv : Vote (x ≤ cap B p i) (x ≤ cap B q i) (x ≤ cap B r i)) :
    x ≤ cap B (mid p q r) i := by
  have he (a : ℝ) (ha : Inside a) (hc : x ≤ cap B a i) :=
    (nine_iff h ha i i (mul_pos hx hx)).mp (mul_self_le_mul_self hx.le hc)
  have hs : safe B i i (x*x) := by
    rcases hv with ⟨a,_⟩|⟨a,_⟩|⟨b,_⟩
    · exact (he p hp a).1
    · exact (he p hp a).1
    · exact (he q hq b).1
  have hm := inside_mid hp hq hr
  have hb := (nine_iff h hm i i (mul_pos hx hx)).mpr ⟨hs,mid_ge.mpr
    (vote_map hv (fun a => (he p hp a).2.1) (fun a => (he q hq a).2.1)
      (fun a => (he r hr a).2.1)),mid_le.mpr
    (vote_map hv (fun a => (he p hp a).2.2) (fun a => (he q hq a).2.2)
      (fun a => (he r hr a).2.2))⟩
  exact le_of_not_gt fun hgt =>
    (mul_self_lt_mul_self (cap_pos h hm i).le hgt).not_ge hb

theorem median (h : Regular B) (hu : Admissible B u) (hv : Admissible B v)
    (hw : Admissible B w) : Admissible B (center u v w) := by
  obtain ⟨pu,xu,cu,lu,uu⟩ := hu
  obtain ⟨pv,xv,cv,lv,uv⟩ := hv
  obtain ⟨pw,xw,cw,lw,uw⟩ := hw
  have h0 (i : ι) : 0 < (center u v w).x i := mid_pos (xu i) (xv i)
  have hl (i : ι) : Vote (u.x i ≤ (center u v w).x i) (v.x i ≤ (center u v w).x i)
      (w.x i ≤ (center u v w).x i) := mid_le.mp le_rfl
  have hh (i : ι) : Vote ((center u v w).x i ≤ u.x i) ((center u v w).x i ≤ v.x i)
      ((center u v w).x i ≤ w.x i) := mid_ge.mp le_rfl
  refine ⟨inside_mid pu pv pw,h0,fun i => cap_mid h i pu pv pw (h0 i)
    (vote_map (hh i) (fun a => a.trans (cu i)) (fun a => a.trans (cv i))
      (fun a => a.trans (cw i))),?_,?_⟩
  · intro i j c hc
    rcases vote_meet (hl i) (hl j) with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact (lu i j c hc).trans (mul_le_mul a b (xu j).le (h0 i).le)
    · exact (lv i j c hc).trans (mul_le_mul a b (xv j).le (h0 i).le)
    · exact (lw i j c hc).trans (mul_le_mul a b (xw j).le (h0 i).le)
  · intro i j c hc
    rcases vote_meet (hh i) (hh j) with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact (mul_le_mul a b (h0 j).le (xu i).le).trans (uu i j c hc)
    · exact (mul_le_mul a b (h0 j).le (xv i).le).trans (uv i j c hc)
    · exact (mul_le_mul a b (h0 j).le (xw i).le).trans (uw i j c hc)

end Panel

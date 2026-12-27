import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A fourth-order sign certificate with either two double contacts
or one double contact and two boundary contacts. -/
open Set
noncomputable section
namespace Moment

structure Jet (l u : ℝ) where
  f : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  g : ℝ → ℝ
  j : ℝ → ℝ
  d1 : ∀ x ∈ Icc l u, HasDerivAt f (d x) x
  d2 : ∀ x ∈ Icc l u, HasDerivAt d (e x) x
  d3 : ∀ x ∈ Icc l u, HasDerivAt e (g x) x
  d4 : ∀ x ∈ Icc l u, HasDerivAt g (j x) x

variable {l u a b c d x : ℝ}

def minus (F G : Jet l u) : Jet l u where
  f := fun y => F.f y - G.f y
  d := fun y => F.d y - G.d y
  e := fun y => F.e y - G.e y
  g := fun y => F.g y - G.g y
  j := fun y => F.j y - G.j y
  d1 := fun y h => (F.d1 y h).fun_sub (G.d1 y h)
  d2 := fun y h => (F.d2 y h).fun_sub (G.d2 y h)
  d3 := fun y h => (F.d3 y h).fun_sub (G.d3 y h)
  d4 := fun y h => (F.d4 y h).fun_sub (G.d4 y h)

theorem between {f D : ℝ → ℝ} (hf : ∀ y ∈ Icc l u, HasDerivAt f (D y) y)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (h : a < b) (za : f a = 0) (zb : f b = 0) :
    ∃ y ∈ Icc l u, a < y ∧ y < b ∧ D y = 0 := by
  have inc := Icc_subset_Icc ha.1 hb.2
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_zero (f' := D) h
    (fun y hy => (hf y (inc hy)).continuousAt.continuousWithinAt) (za.trans zb.symm)
    (fun y hy => hf y (inc (Ioo_subset_Icc_self hy)))
  exact ⟨y,inc (Ioo_subset_Icc_self hy),hy.1,hy.2,he⟩

theorem four_slopes (F : Jet l u) (hn : ∀ y ∈ Icc l u, F.j y < 0)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hc : c ∈ Icc l u) (hd : d ∈ Icc l u)
    (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (za : F.d a = 0) (zb : F.d b = 0) (zc : F.d c = 0) (zd : F.d d = 0) : False := by
  obtain ⟨_,hr,_,hr',zr⟩ := between F.d2 ha hb h1 za zb
  obtain ⟨_,hs,hs',hs'',zs⟩ := between F.d2 hb hc h2 zb zc
  obtain ⟨_,ht,ht',_,zt⟩ := between F.d2 hc hd h3 zc zd
  obtain ⟨_,hp,_,hp',zp⟩ := between F.d3 hr hs (hr'.trans hs') zr zs
  obtain ⟨_,hq,hq',_,zq⟩ := between F.d3 hs ht (hs''.trans ht') zs zt
  obtain ⟨y,hy,_,_,zy⟩ := between F.d4 hp hq (hp'.trans hq') zp zq
  exact (hn y hy).ne zy

theorem double_contacts (F : Jet l u) (hn : ∀ y ∈ Icc l u, F.j y < 0)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (h : a < b)
    (za : F.f a = 0) (zb : F.f b = 0) (da : F.d a = 0) (db : F.d b = 0)
    (hx : x ∈ Icc l u) (xa : x ≠ a) (xb : x ≠ b) (zx : F.f x = 0) : False := by
  obtain ⟨_,hy,hy1,hy2,zy⟩ := between F.d1 ha hb h za zb
  rcases lt_or_gt_of_ne xa with h1|h1
  · obtain ⟨_,hr,_,hr',zr⟩ := between F.d1 hx ha h1 zx za
    exact four_slopes F hn hr ha hy hb hr' hy1 hy2 zr da zy db
  rcases lt_or_gt_of_ne xb with h2|h2
  · obtain ⟨_,hr,hr1,hr2,zr⟩ := between F.d1 ha hx h1 za zx
    obtain ⟨_,hs,hs1,hs2,zs⟩ := between F.d1 hx hb h2 zx zb
    exact four_slopes F hn ha hr hs hb hr1 (hr2.trans hs1) hs2 da zr zs db
  · obtain ⟨_,hr,hr',_,zr⟩ := between F.d1 hb hx h2 zb zx
    exact four_slopes F hn ha hy hb hr hy1 hy2 hr' da zy db zr

theorem edge_contacts (F : Jet l u) (hn : ∀ y ∈ Icc l u, F.j y < 0)
    (ha : a ∈ Ioo l u) (zl : F.f l = 0) (zu : F.f u = 0)
    (za : F.f a = 0) (da : F.d a = 0)
    (hx : x ∈ Ioo l u) (xa : x ≠ a) (zx : F.f x = 0) : False := by
  have hlu := ha.1.le.trans ha.2.le
  have h0 : l ∈ Icc l u := ⟨le_rfl,hlu⟩
  have h1 : u ∈ Icc l u := ⟨hlu,le_rfl⟩
  have hx' := Ioo_subset_Icc_self hx
  have ha' := Ioo_subset_Icc_self ha
  rcases lt_or_gt_of_ne xa with h|h
  · obtain ⟨_,hr,_,hr2,zr⟩ := between F.d1 h0 hx' hx.1 zl zx
    obtain ⟨_,hs,hs1,hs2,zs⟩ := between F.d1 hx' ha' h zx za
    obtain ⟨_,ht,ht1,_,zt⟩ := between F.d1 ha' h1 ha.2 za zu
    exact four_slopes F hn hr hs ha' ht (hr2.trans hs1) hs2 ht1 zr zs da zt
  · obtain ⟨_,hr,_,hr2,zr⟩ := between F.d1 h0 ha' ha.1 zl za
    obtain ⟨_,hs,hs1,hs2,zs⟩ := between F.d1 ha' hx' h za zx
    obtain ⟨_,ht,ht1,_,zt⟩ := between F.d1 hx' h1 hx.2 zx zu
    exact four_slopes F hn hr ha' hs ht hr2 hs1 (hs2.trans ht1) zr da zs zt
end Moment

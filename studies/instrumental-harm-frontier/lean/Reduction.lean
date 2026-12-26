import Cuts

/-! Exact disintegration by defier share f and usable stayer masses x,y. -/

noncomputable section
namespace IV
open Finset

variable {n : ℕ}


structure Cell (o : Data n) (d : Rule n) (f x y : ℝ) : Prop where
  lo : o.lo ≤ f
  hi : f ≤ o.hi
  x0 : 0 ≤ x
  xX : x ≤ o.X d
  y0 : 0 ≤ y
  yY : y ≤ o.Y d
  e0 : 0 ≤ total o.r - f - x
  eE : total o.r - f - x ≤ o.E d
  g0 : 0 ≤ total o.s - f - y
  gG : total o.s - f - y ≤ o.G d

structure Window (o : Data n) (d : Rule n) (x y : ℝ) : Prop where
  lohi : o.lo ≤ o.hi
  x0 : 0 ≤ x
  xX : x ≤ o.X d
  y0 : 0 ≤ y
  yY : y ≤ o.Y d
  xl : total o.r - o.hi - o.E d ≤ x
  xh : x ≤ total o.r - o.lo
  yl : total o.s - o.hi - o.G d ≤ y
  yh : y ≤ total o.s - o.lo
  diffL : total o.r - total o.s - o.E d ≤ x - y
  diffH : x - y ≤ total o.r - total o.s + o.G d

variable {o : Data n} {w : Law n} {d : Rule n} {x y f z : ℝ}

theorem window_iff (ho : Valid o) : Window o d x y ↔ ∃ f, Cell o d f x y := by
  constructor
  · rintro ⟨h,hx,hX,hy,hY,hxl,hxh,hyl,hyh,hl,hh⟩
    have he : 0 ≤ o.E d := post_nn ho.u _
    have hg : 0 ≤ o.G d := pre_nn ho.v _
    let a := total o.r - x - o.E d
    let b := total o.s - y - o.G d
    have l₁ : o.lo ≤ max o.lo (max a b) := le_max_left _ _
    have l₂ : a ≤ max o.lo (max a b) := le_max_of_le_right (le_max_left _ _)
    have l₃ : b ≤ max o.lo (max a b) := le_max_of_le_right (le_max_right _ _)
    have u₁ : max o.lo (max a b) ≤ o.hi := by
      unfold a b; exact max_le h (max_le (by linarith) (by linarith))
    have u₂ : max o.lo (max a b) ≤ total o.r - x := by
      unfold a b; exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have u₃ : max o.lo (max a b) ≤ total o.s - y := by
      unfold a b; exact max_le (by linarith) (max_le (by linarith) (by linarith))
    refine ⟨_,l₁,u₁,hx,hX,hy,hY,sub_nonneg.mpr ?_,?_,sub_nonneg.mpr ?_,?_⟩
    · linarith
    · unfold a b at *; linarith
    · linarith
    · unfold a b at *; linarith
  · rintro ⟨f,hl,hh,hx,hX,hy,hY,he,hE,hg,hG⟩
    exact ⟨hl.trans hh,hx,hX,hy,hY,by linarith,by linarith,by linarith,by linarith,
      by linarith,by linarith⟩

theorem Fits.cell (h : Fits o w) (d : Rule n) :
    Cell o d (total (row w.F)) (pre (row w.N) (edge n d)) (post (col w.A) (d 0)) := by
  have hn : total o.r - total (row w.F) = total (row w.N) := by
    rw [h.fr,total_sub]; ring
  have ha : total o.s - total (row w.F) = total (col w.A) := by
    rw [total_row, h.fs,total_sub]; ring
  have he : total (col w.A) - post (col w.A) (d 0) = pre (col w.A) (d 0) := by
    rw [post]; ring
  refine ⟨h.lo,h.hi,pre_nn h.N.nn _,pre_comp h.N.le _,post_nn h.A.nn _,post_comp h.A.le _,
    ?_,?_,?_,?_⟩
  · rw [hn]; exact post_nn h.N.nn _
  · rw [hn]; exact post_comp h.N.le _
  · rw [ha,he]; exact pre_nn h.A.nn _
  · rw [ha,he]; exact pre_comp h.A.le _

theorem Fits.lower (h : Fits o w) (ho : Valid o) (hd : ValidRule d) :
    frontier o d (pre (row w.N) (edge n d)) (post (col w.A) (d 0)) ≤ cost d w := by
  have h₁ := envelope_lower h.c h.cR h.cS h.N h.A hd
  have h₂ := envelope_lower h.f h.fr h.fs h.N h.A hd
  have hn := never_le h.nvr hd
  have ha : total (col w.A) - post (col w.A) (d 0) ≤ loss d w.A := by
    rw [post]; linarith [always_le h.alw hd]
  unfold post at hn
  unfold cost frontier
  linarith [h.mass ho]

/-- Every point in the three-dimensional cell lifts, with equality at the frontier. -/
theorem Cell.lift (h : Cell o d f x y) (ho : Valid o) (hd : ValidRule d) :
    ∃ w, Fits o w ∧ total (row w.F) = f ∧ pre (row w.N) (edge n d) = x ∧
      post (col w.A) (d 0) = y ∧ cost d w = frontier o d x y := by
  obtain ⟨N,hN,tN,mN,eN⟩ := attain_pre ho.u (edge_le d)
    h.x0 h.xX h.e0 h.eE
  obtain ⟨A,hA,tA,mA,eA⟩ := attain_post ho.v (hd.top 0) h.y0 h.yY h.g0 h.gG
  have tc : total (o.R-N) = total (o.S-A) := by
    rw [total_sub,total_sub,tN,tA]; linarith [ho.arm0,ho.arm1]
  have tf : total (o.r-N) = total (o.s-A) := by
    rw [total_sub,total_sub,tN,tA]; ring
  obtain ⟨C,hC,rC,cC,lC⟩ := envelope_upper (o := o)
    (fun i => sub_nonneg.mpr ((hN.le i).trans (min_le_left _ _)))
    (fun i => sub_nonneg.mpr ((hA.le i).trans (min_le_left _ _))) tc hd eN eA
  obtain ⟨F,hF,rF,cF,lF⟩ := envelope_upper (o := o)
    (fun i => sub_nonneg.mpr ((hN.le i).trans (min_le_right _ _)))
    (fun i => sub_nonneg.mpr ((hA.le i).trans (min_le_right _ _))) tf hd eN eA
  have hf : total (row F) = f := by rw [rF,total_sub,tN]; ring
  let w : Law n := ⟨C,F,extreme N (Fin.last n),trans (extreme A 0)⟩
  have rn : row w.N = N := extreme_row N _
  have ca : col w.A = A := extreme_row A _
  have hw : Fits o w := by
    refine ⟨hC,hF,extreme_nn hN.nn _,fun i j => extreme_nn hA.nn 0 j i,?_,?_,?_,?_,
      h.lo.trans_eq hf.symm,hf.trans_le h.hi⟩
    · rw [rn]; exact rC
    · rw [rn]; exact rF
    · rw [ca]; exact cC
    · rw [ca]; exact cF
  refine ⟨w,hw,hf,by rw [rn,mN],by rw [ca,mA],le_antisymm ?_ ?_⟩
  · change loss d C + loss d F + loss d (extreme N (Fin.last n)) +
      loss d (trans (extreme A 0)) ≤ _
    have hsum : total (o.R-N) + total (o.r-N) + total N + total A = 1 := by
      rw [total_sub,total_sub,tN,tA]; linarith [ho.arm0]
    rw [never_attain N hd,always_attain,post,mN,frontier]
    unfold post at mA
    linarith
  · have hl := hw.lower ho hd
    rwa [rn,ca,mN,mA] at hl

theorem frontier_iff (ho : Valid o) (hd : ValidRule d) :
    (∃ w, Fits o w ∧ cost d w ≤ z) ↔
    ∃ x y, Window o d x y ∧ frontier o d x y ≤ z := by
  constructor
  · rintro ⟨w,h,hz⟩
    exact ⟨_,_,(window_iff ho).mpr ⟨_,h.cell d⟩,(h.lower ho hd).trans hz⟩
  · rintro ⟨x,y,h,hz⟩
    obtain ⟨f,hf⟩ := (window_iff ho).mp h
    obtain ⟨w,hw,_,_,_,he⟩ := hf.lift ho hd
    exact ⟨w,hw,he.trans_le hz⟩

end IV

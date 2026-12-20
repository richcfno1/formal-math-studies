import Coins

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


/-- Sufficiently large defects below one can be found in any short interval. -/
def Find (a q : ℝ) (W : ℤ) := ∀ b : ℤ, ∃ z r, b≤z ∧ z≤b+W ∧ defect a z r ∧ q≤r ∧ r<1

def Upper (a : ℝ) (p : ℕ) := ∃ q : ℝ, ∃ W : ℤ, 0<q ∧ q<1 ∧ 0≤W ∧
  Find a q W ∧ ∀ x : ℤ, ∃ r, defect a x r ∧ 0≤r ∧ r≤p*q

/-- Defects attainable with fewer than p generators leave a recurrent gap. -/
def Lower (a : ℝ) (p : ℕ) := ∃ R : ℝ, ∃ W : ℤ, 0<R ∧ 0≤W ∧
  (∀ x : ℤ, ∀ r, defect a x r → r<1 → r≤R) ∧
  (∀ b : ℤ, ∃ z r, b≤z ∧ z≤b+W ∧ defect a z r ∧ ((p:ℝ)-1)*R<r ∧ r<a)

variable {q : ℝ} {W b d : ℤ}

theorem spend (ha : 1≤a) (hq : 0<q) (hq' : q<1) (hw : 0≤W) (hf : Find a q W)
    (hd : 0≤d) (hb : coin a n≤b) (h : defect a x r)
    (hr : 0≤r) (hr' : r≤(p+1:ℝ)*q)
    (hx : ((p:ℤ)+1)*(b+p*(W+d))≤x) :
    ∃ l : List ℤ, (∀ z ∈ l, InTail a n z ∧ b≤z) ∧ l.sum=x ∧ l.length≤p+1 ∧
      l.Pairwise (fun u v => u+d≤v) := by
  induction p generalizing b x r with
  | zero =>
    norm_num at hx hr'
    have ht := (tail_iff ha).mpr ⟨hb.trans hx,_,h,hr,hr'.trans_lt hq'⟩
    exact ⟨[x],by simp [ht,hx],by simp,le_rfl,by simp⟩
  | succ p ih =>
    have hh : 0≤b := by have := coin_ge ha n;omega
    have hx' : b≤x := by
      have hl : 1≤(p.succ:ℤ)+1 := by omega
      have hu : b≤b+(p.succ:ℤ)*(W+d) := le_add_of_nonneg_right (by positivity)
      exact le_trans (by simpa using mul_le_mul hl hu hh (by omega)) hx
    rcases lt_or_ge r 1 with hu|hu
    · have ht := (tail_iff ha).mpr ⟨hb.trans hx',_,h,hr,hu⟩
      exact ⟨[x],by simp [ht,hx'],by simp,by simp,by simp⟩
    obtain ⟨z,t,hz,hzu,ht,htl,htu⟩ := hf b
    have hg := (tail_iff ha).mpr ⟨hb.trans hz,_,ht,hq.le.trans htl,htu⟩
    push_cast at hx hr'
    have he : ((p:ℤ)+1)*(b+W+d+p*(W+d))≤x-z := by
      have h2 : z≤b+((p:ℤ)+1)*(W+d) := by nlinarith
      linarith
    obtain ⟨l,hl,hs,hj,hp⟩ := ih (b:=b+W+d) (by omega) (h.sub ht)
      (by linarith) (by linarith) he
    refine ⟨z::l,?_,by rw [List.sum_cons,hs];omega,by rw [List.length_cons];omega,?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨⟨hg,hz⟩,fun i hi => ⟨(hl i hi).1,by have := (hl i hi).2;omega⟩⟩
    exact List.pairwise_cons.mpr ⟨fun i hi => by have := (hl i hi).2;omega,hp⟩

theorem sparse_upper (ha : 1≤a) (hp : 0<p) (h : Upper a p) :
    ∃ C : ℤ, 0≤C ∧ ∀ d : ℤ, 0≤d → ∀ n : ℕ, ∀ x : ℤ,
      p*coin a n+C+(p:ℤ)*(p-1)*d≤x → Sparse a n p d x := by
  obtain ⟨q,W,hq,hq',hw,hf,hu⟩ := h
  cases p with
  | zero => omega
  | succ k =>
    refine ⟨((k:ℤ)+1)*k*W,by positivity,fun d hd n x hx => ?_⟩
    obtain ⟨r,hr,h1,h2⟩ := hu x
    push_cast at hx h2
    obtain ⟨l,hl,hs,hj,hp⟩ := spend ha hq hq' hw hf hd (le_refl (coin a n))
      hr h1 h2 (by linarith)
    exact ⟨l,fun z hz => (hl z hz).1,hs,hj,hp⟩

theorem sum_defect {R : ℝ} (hR : ∀ z : ℤ, ∀ s, defect a z s → s<1 → s≤R)
    {l : List ℤ} (h : ∀ z ∈ l, InTail a n z) :
    ∃ r, defect a l.sum r ∧ 0≤r ∧ r≤l.length*R := by
  induction l with
  | nil => exact ⟨0,⟨0,by simp⟩,le_rfl,by simp⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨t,ht,hl,hu⟩ := h.1.res
    obtain ⟨r,hr,h1,h2⟩ := ih h.2
    exact ⟨t+r,ht.add hr,add_nonneg hl h1,by rw [List.length_cons];push_cast
                                             linarith [hR x t ht hu]⟩

theorem obstacle (ha : 1≤a) (h : Lower a p) :
    ∃ C : ℤ, 0<C ∧ ∀ b : ℤ, ∃ x, b-C≤x ∧ x<b ∧
      ∀ n, ∀ l : List ℤ, (∀ z ∈ l, InTail a n z) → l.sum=x → p≤l.length := by
  obtain ⟨R,W,hR,hw,hl,hu⟩ := h
  refine ⟨W+1,by omega,fun b => ?_⟩
  obtain ⟨x,r,hx,h1,hr,h2,h3⟩ := hu (b-(W+1))
  refine ⟨x,hx,by omega,fun n l h he => ?_⟩
  obtain ⟨t,ht,h4,h5⟩ := sum_defect hl h
  rw [he] at ht
  have := defect.le (by linarith : 0<a) hr ht h3 h4
  by_contra! hc
  have : (l.length:ℝ)+1≤p := by exact_mod_cast hc
  nlinarith

end Beatty

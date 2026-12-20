import Windows
import Mathlib.NumberTheory.DiophantineApproximation.Basic

noncomputable section
namespace Beatty
open scoped Classical

variable {a r t : ℝ} {x y z : ℤ} {n p : ℕ}


theorem small_step (hi : Irrational a) {e : ℝ} (he : 0<e) :
    ∃ j δ, defect a j δ ∧ 0<δ ∧ δ<e := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  obtain ⟨j,k,hk,_,hh⟩ := Real.exists_int_int_abs_mul_sub_le a (Nat.zero_lt_succ n)
  have hu : 1/((n.succ:ℝ)+1)<e :=
    lt_of_le_of_lt (by push_cast;gcongr;linarith) hn
  have hv := hh.trans_lt hu
  have hne := (hi.intCast_mul hk.ne').ne_int j
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [abs_of_neg (sub_neg.mpr hl)] at hv
    exact ⟨-j,_,⟨-k,rfl⟩,by push_cast;linarith,by push_cast;linarith⟩
  exact ⟨j,_,⟨k,rfl⟩,by linarith,by linarith [le_abs_self ((k:ℝ)*a-j)]⟩

theorem windows (ha : 0<a) (hi : Irrational a) {u v : ℝ} (h0 : 0≤u) (hu : u<v) (hv : v≤a) :
    ∃ W : ℤ, 0≤W ∧ ∀ b : ℤ, ∃ z r, b≤z ∧ z≤b+W ∧ defect a z r ∧ u<r ∧ r<v := by
  obtain ⟨j,δ,hj,hδ,he⟩ := small_step hi (sub_pos.mpr hu)
  let K := ⌈a/δ+1⌉
  let M := K*|j|
  have hk : a/δ+1≤(K:ℝ) := Int.le_ceil _
  have hK : 0≤K := Int.ceil_nonneg (by positivity)
  refine ⟨2*M,by unfold M;positivity,fun b => ?_⟩
  obtain ⟨s,hs,h1,h2⟩ := residue ha (b+M)
  let k := ⌊(u-s)/δ⌋ + 1
  have hl : u-s<(k:ℝ)*δ := (div_lt_iff₀ hδ).mp
    (by unfold k;push_cast;exact Int.lt_floor_add_one _)
  have hr : ((k:ℝ)-1)*δ ≤ u-s := (le_div_iff₀ hδ).mp
    (by unfold k;push_cast;simpa using Int.floor_le ((u-s)/δ))
  have hb : |k|≤K := by
    apply (Int.cast_le (R:=ℝ)).mp
    rw [Int.cast_abs,abs_le]
    have h3 : a≤((K:ℝ)-1)*δ := (div_le_iff₀ hδ).mp (by linarith)
    constructor <;> nlinarith
  have hm : -M≤k*j ∧ k*j≤M := by
    rw [← abs_le,abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  exact ⟨b+M+k*j,_,by omega,by omega,hs.add (hj.scale k),by linarith,by linarith⟩

theorem irrational_upper (ha : 1<a) (hi : Irrational a) (hp : a<p) :
    Upper a p := by
  have hp' : 0<(p:ℝ) := by linarith
  obtain ⟨q,hq,hq'⟩ := exists_between (show a/(p:ℝ)<1 from
    (div_lt_one hp').mpr hp)
  have hq0 : 0<q := lt_trans (div_pos (by linarith) hp') hq
  obtain ⟨W,hw,hW⟩ := windows (by linarith) hi hq0.le hq' ha.le
  refine ⟨q,W,hq0,hq',hw,?_,fun x => ?_⟩
  · intro b
    obtain ⟨z,r,hl,hu,h,hh,h'⟩ := hW b
    exact ⟨z,r,hl,hu,h,hh.le,h'⟩
  obtain ⟨r,hr,h1,h2⟩ := residue (show 0<a by linarith) x
  exact ⟨r,hr,h1,by linarith [(div_lt_iff₀ hp').mp hq]⟩

theorem irrational_lower (ha : 1<a) (hi : Irrational a) (hp : a<p)
    (hl : (p:ℝ)-1<a) : Lower a p := by
  obtain ⟨W,hw,hW⟩ := windows (by linarith) hi (by linarith) hl (le_refl a)
  exact ⟨1,W,by norm_num,hw,fun _ _ _ h => h.le,by simpa using hW⟩

theorem irrational_windows (ha : 1<a) (hi : Irrational a) :
    Upper a ⌈a⌉₊ ∧ Lower a ⌈a⌉₊ := by
  have hh : a<(⌈a⌉₊:ℝ) := (Nat.le_ceil a).lt_of_ne (hi.ne_nat _)
  exact ⟨irrational_upper ha hi hh,irrational_lower ha hi hh
    (by linarith [Nat.ceil_lt_add_one (show 0≤a by linarith)])⟩

end Beatty

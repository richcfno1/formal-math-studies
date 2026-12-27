import Separation
import Blowup
import Tunnel

/-!
# A pair of cliques separated by a path

The endpoint fibers have size L+1. The centre has j extra vertices.
The remaining fibers are singletons. We keep the two length parameters independent.
-/

open Finset
open scoped Classical
noncomputable section
namespace Shearer
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : V → ℝ} {S T : Finset V}

open SimpleGraph

def sizes (L k j : ℕ) (i : Fin (k+k+1)) : ℕ :=
  1 + (if i = 0 then L else 0) + (if i = Fin.last (k+k) then L else 0) +
    (if i = (⟨k, by omega⟩ : Fin (k+k+1)) then j else 0)

def bar (L k j : ℕ) : SimpleGraph (Σ i, Fin (sizes L k j i)) :=
  blow (pathGraph (k+k+1)) (sizes L k j)

theorem sizes_pos (L k j : ℕ) (i : Fin (k+k+1)) : 0 < sizes L k j i := by
  unfold sizes
  omega

theorem bar_size (L k j : ℕ) :
    Fintype.card (Σ i, Fin (sizes L k j i)) = 2*L+2*k+1+j := by
  rw [blow_card_eq]
  simp [sizes, sum_add_distrib]
  omega

theorem bar_connected (L k j : ℕ) : (bar L k j).Connected :=
  blow_connected (connected_pathGraph_add_one _) (sizes_pos _ _ _)

theorem bar_diameter (L j : ℕ) {k : ℕ} (hk : 0 < k) :
    (∀ i v, (bar L k j).dist i v ≤ 2*k) ∧ ∃ i v, (bar L k j).dist i v = 2*k := by
  have hc := connected_pathGraph_add_one (k+k)
  have hu (i v) : (bar L k j).dist i v ≤ 2*k :=
    (blow_dist hc (sizes_pos _ _ _) i v).trans
      (max_le (by omega) ((path_diameter _).1 _ _ |>.trans (by omega)))
  let u : Σ i, Fin (sizes L k j i) := ⟨0, ⟨0, sizes_pos _ _ _ _⟩⟩
  let v : Σ i, Fin (sizes L k j i) := ⟨Fin.last (k+k), ⟨0, sizes_pos _ _ _ _⟩⟩
  refine ⟨hu, u, v, le_antisymm (hu u v) ?_⟩
  have he := blow_dist_lower hc (sizes_pos L k j) u v
  change (pathGraph (k+k+1)).dist 0 (Fin.last (k+k)) ≤ _ at he
  rw [(path_diameter _).2] at he
  rw [two_mul]
  exact he

theorem scaled_weights {L k j : ℕ} (hk : 0 < k) {q : ℝ} (hq : q * (L+1) = 1)
    (i : Fin (k+k+1)) : q * (1-q) * sizes L k j i =
      pathWeight k (1-q) (q*(1-q)) (((j:ℝ)+1)*(q*(1-q))) i := by
  have h : q * (1-q) * ((L:ℝ)+1) = 1-q := by
    rw [mul_right_comm,hq,one_mul]
  unfold sizes pathWeight
  have hz : i = 0 ↔ i.val = 0 := Fin.ext_iff
  have he : i = Fin.last (k+k) ↔ i.val = k+k := Fin.ext_iff
  have hm : i = (⟨k, by omega⟩ : Fin (k+k+1)) ↔ i.val = k := Fin.ext_iff
  simp only [hz,he,hm]
  split_ifs <;> first | omega | simp
  all_goals linarith only [h]

theorem bar_eval {L k j : ℕ} (hk : 0 < k) {q : ℝ} (hq : q * (L+1) = 1) (t : ℝ) :
    Z (bar L k j) (fun _ => t * (q * (1-q))) univ =
      Z (pathGraph (k+k+1)) (fun i => t * pathWeight k (1-q) (q*(1-q)) (((j:ℝ)+1)*(q*(1-q))) i)
        univ := by
  rw [bar, blow_Z]
  congr 1
  funext i
  rw [mul_assoc, scaled_weights hk hq]

variable [Fintype V]

omit [DecidableEq V] in
theorem real_zero {x : ℝ} : I G x = 0 ↔ Z G (fun _ => x) univ = 0 := by
  rw [real_eval,Complex.ofReal_eq_zero]

theorem first_before {b x : ℝ} (hb : First G b) (hx : 0 < x)
    (hneg : Z G (fun _ => x) univ < 0) : b < x := by
  let w := fun _ : V => (1 : ℝ)
  have hcont := ray_continuous G w univ
  have h0 := ray_at_zero G w univ
  simp only [w, mul_one] at hcont h0
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc' hx.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hneg.le, h0.ge.trans' zero_le_one⟩)
  have hyx := lt_of_le_of_ne hy.2 (fun h => hneg.ne (by rw [← h]; exact hz))
  by_cases he : y = b
  · rwa [← he]
  have h := hb.2.2 y (real_zero.mpr hz) (mt Complex.ofReal_inj.mp he)
  rw [Complex.norm_of_nonneg hy.1] at h
  exact h.trans hyx

theorem bar_roots {L k j : ℕ} (hl : 10 ≤ L) (hk : 3 ≤ k) (hj : j ≤ 1) :
    ∃ b x : ℝ, First (bar L k j) b ∧ b < x ∧ I (bar L k j) x = 0 ∧
      x - b ≤ 4 * (1/(L:ℝ))^(k-1) := by
  let q := 1 / ((L:ℝ)+1)
  have hl3 : (10:ℝ) ≤ L := by exact_mod_cast hl
  have hq : 0 < q := by unfold q; positivity
  have hQ : q ≤ 1/4 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hqL : q * ((L:ℝ)+1) = 1 := div_mul_cancel₀ _ (by positivity)
  have hr : q / (1-q) = 1 / (L:ℝ) :=
    (div_eq_div_iff (by linarith) (by linarith)).mpr (by linarith only [hqL])
  let s := q * (1-q)
  have hpos : 0 < s := (tunnel_bulk hq hQ).1
  let e := 2 * (q / (1-q))^(k-1)
  have hcap : ((j:ℝ)+1)*(q*(1-q)) ≤ 3/16 := by
    have hle : (j:ℝ) ≤ 1 := by exact_mod_cast hj
    have hq11 : q ≤ 1/11 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    nlinarith only [mul_le_mul (show (j:ℝ)+1 ≤ 2 by linarith)
      (show q*(1-q) ≤ 1/11 by nlinarith) hpos.le (by norm_num)]
  obtain ⟨hleft,hneg,t,ht,htu,htz⟩ := path_tunnelling_scaled hq hQ hk (le_add_of_nonneg_left (Nat.cast_nonneg j)) hcap
  have heval := bar_eval (k := k) (j := j) (by omega) hqL
  have h1 : Z (bar L k j) (fun _ => s) univ < 0 := by
    have he := heval 1
    simp only [one_mul] at he
    exact he.trans_lt hneg
  obtain ⟨b,hb⟩ := first_exists (bar_connected L k j)
  have hbs := first_before hb hpos h1
  have hlow : (1-e)*s < b := by
    by_contra! h
    have ht' : b/s ≤ 1-e := (div_le_iff₀ hpos).mpr h
    have hp := hleft (b/s) (div_pos hb.1 hpos).le ht'
    rw [← heval] at hp
    change 0 < Z (bar L k j) (fun _ => b/s*s) univ at hp
    rw [div_mul_cancel₀ _ hpos.ne'] at hp
    exact hp.ne' (real_zero.mp hb.2.1)
  refine ⟨b,t*s,hb,hbs.trans (lt_mul_of_one_lt_left hpos ht),
    real_zero.mpr ((heval t).trans htz),?_⟩
  have hepos := (tunnel_scale hq hQ hk).1
  have hs1 : s ≤ 1 := (tunnel_bulk hq hQ).2.trans (by norm_num)
  have hl' : t*s ≤ (1+e)*s := mul_le_mul_of_nonneg_right htu hpos.le
  rw [← hr]
  change t*s - b ≤ 4 * (q / (1-q))^(k-1)
  have hprod : e*s ≤ e := mul_le_of_le_one_right hepos.le hs1
  unfold e at *
  linarith only [hl',hlow,hprod]

end Shearer

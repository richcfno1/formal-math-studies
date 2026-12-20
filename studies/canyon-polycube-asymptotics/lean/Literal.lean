import Walls
import Asymptotic

open Finset
namespace Canyon

open Filter Topology

def bent (n : ℕ) := (strips 0 n).filter fun x => 2 ≤ x.length ∧ 2 ≤ peak x

theorem bent_mem {x : Line} {n : ℕ} (h : x ∈ bent n) :
    pos x ∧ x.sum = n ∧ 2 ≤ x.length ∧ 2 ≤ peak x := by
  obtain ⟨h,w⟩ := mem_filter.mp h
  obtain ⟨p,v⟩ := mem_strips.mp h
  simp [cost] at v
  exact ⟨p,v,w⟩

theorem bent_bound (n : ℕ) (g : 1 ≤ n) : ways 0 n ≤ (bent n).card + 2 := by
  have h : strips 0 n ⊆ insert [n] (insert (List.replicate n 1) (bent n)) := by
    intro x hx
    obtain ⟨p,e⟩ := mem_strips.mp hx
    simp [cost] at e
    simp only [mem_insert]
    by_cases l : 2 ≤ x.length
    swap
    · left
      match x with
      | [] => simp at e;omega
      | [a] => simp at e;rw [e]
      | a::b::y => simp at l
    right
    by_cases t : 2 ≤ peak x
    · exact Or.inr (mem_filter.mpr ⟨hx,l,t⟩)
    left
    have v : x = List.replicate x.length 1 :=
      List.eq_replicate_of_mem (fun a h => by have := p a h;have := mem_le h;omega)
    rw [v] at e
    simp at e
    rwa [← e]
  exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (card_insert_le _ _) 1))

theorem plane_distinct {u v : Fin 3} {x y : Line} {n : ℕ} (h : x ∈ bent n)
    (e : wall u x = wall v y) : u = v := by
  obtain ⟨p,_,b,d⟩ := bent_mem h
  have z : x ≠ [] := by intro g;simp [g] at b
  obtain ⟨i,_,k⟩ := ht_peak z
  have w : xy u 1 0 ∈ wall v y := by rw [← e,wall_mem,ht_pos p];exact b
  have m : xy u i 1 ∈ wall v y := by rw [← e,wall_mem,k];exact d
  fin_cases u <;> simp [xy] at w m <;>
    have a := wall_coord w <;> have g := wall_coord m <;>
    fin_cases v <;> simp_all

theorem wall_count {cut : ℤ} (c : 0 ≤ cut) (n : ℕ) :
    3 * (bent n).card ≤ (literalSet cut n).card := by
  let f (p : Fin 3 × Line) := wall p.1 p.2
  have e : #(univ ×ˢ bent n : Finset (Fin 3 × Line)) = 3*(bent n).card := by simp
  rw [← e]
  apply card_le_card_of_injOn f
  · rintro ⟨u,x⟩ g
    obtain ⟨p,t,b,_⟩ := bent_mem (mem_product.mp g).2
    exact literal_mem.mpr ⟨wall_poly u (x:=x) p (by intro z;change 2 ≤ x.length at b;simp [z] at b),
      wall_rule _ _ c,(wall_size _ _).trans t⟩
  rintro ⟨u,x⟩ hx ⟨v,y⟩ hy r
  change wall u x = wall v y at r
  have w := (mem_product.mp hx).2
  have z := (mem_product.mp hy).2
  obtain rfl := plane_distinct w r
  exact Prod.ext rfl (wall_inj (bent_mem w).1 (bent_mem z).1 r)

noncomputable def actual (cut : ℤ) (n : ℕ) : ℝ := (literalSet cut n).card

theorem obstruction {cut : ℤ} (c : 0 ≤ cut) {n : ℕ} (g : 1 ≤ n) :
    3*(2:ℝ)^n ≤ 2*actual cut n + 12 := by
  have k : 2 * ways 0 n = 2^n := by
    cases n with
    | zero => omega
    | succ n => rw [comp,pow_succ']
  unfold actual
  exact_mod_cast (show 3*2^n ≤ 2*(literalSet cut n).card + 12 by
    have := bent_bound n g
    have := wall_count c n
    omega)

theorem literal_false {cut : ℤ} (c : 0 ≤ cut) :
    ¬ Tendsto (fun n : ℕ => actual cut n / model n) atTop (𝓝 1) := by
  intro h
  have u : Tendsto (fun n : ℕ => actual cut n / 2^n) atTop (𝓝 1) := by
    have v := h.mul basic_limit
    rw [mul_one] at v
    apply v.congr'
    filter_upwards with n
    have p : 0 < model n := lt_of_lt_of_le (by positivity) (model_min n).2
    exact div_mul_div_cancel₀ p.ne'
  obtain ⟨n,hn,r⟩ := ((eventually_ge_atTop (5:ℕ)).and
    (u.eventually_lt_const (show (1:ℝ) < 5/4 by norm_num))).exists
  rw [div_lt_iff₀ (by positivity)] at r
  have b : (2:ℝ)^5 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  linarith [obstruction c (show 1 ≤ n by omega)]

end Canyon

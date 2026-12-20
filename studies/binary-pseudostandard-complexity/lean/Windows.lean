import Budget
namespace SixN

abbrev Block (n : Nat) := Fin n → Bool
def factor (u : Stream) (i n : Nat) : Block n := fun j => u (i+j.val)

noncomputable def window (u : Stream) (n : Nat) (t f : Bool) (k : Nat) (z : Bool) :
    Block n := fun j =>
  (if k+j.val<n then u (n-1-(k+j.val)) else tailAt u n t f (k+j.val-n)) ^^ z

def Listed (u : Stream) (n : Nat) (B : Size) (v : Block n) :=
  ∃ t f k z, 0<k ∧ k≤B t f ∧ v=window u n t f k z

variable {u : Stream} {m p n k i : Nat} {e f t : Bool} {H : Bool → Nat} {B : Size}

theorem Match.same_window (a : Match u n f k) (t : Bool) (z : Bool) :
    window u n t f k z=window u n false f k z := by
  funext j
  have := j.isLt
  unfold window
  split
  · rfl
  · cases t
    · rfl
    rw [a _ (by omega)]

theorem Listed.translate {v : Block n} (l : Listed u n B v) (e t : Bool) :
    Listed u n B (fun j => v j ^^ e ^^ t) := by
  obtain ⟨a,f,k,z,d,h,rfl⟩ := l
  refine ⟨a,f,k,z ^^ e ^^ t,d,h,?_⟩
  funext j
  simp only [window,Bool.xor_assoc]

theorem stable (nm : n≤m) (l : slot u m t f≤n) :
    slot u n t f = slot u m t f := by
  have := limit u n t f
  exact Nat.le_antisymm ((spec u n t f).le (by omega)) ((spec u m t f).le (by omega))

theorem span (d : Budget u n B H) (hm : 0<m) (np : n≤p)
    (a : Next u m p) (b : Mirror u m e) (c : Closes u m p t)
    (hk : 0<k) (kp : k≤p-m) (s : k+slot u m t (u m ^^ e)≤n+1) :
    k≤B t (u m ^^ e) ∧ ∀ i, m+i<p →
      tailAt u n t (u m ^^ e) i=(u (m+i) ^^ e) := by
  by_cases y : m<n ∧ t=e
  · obtain ⟨mn,rfl⟩ := y
    have h := d.extra m p t mn np a b c.2.1
    refine ⟨Nat.le_trans kp h,?_⟩
    intro i _
    rw [tailAt,a.trim mn np]
    exact recent b a i
  have q : slot u n t (u m ^^ e)=slot u m t (u m ^^ e) := by
    by_cases mn : m<n
    · have z : t≠e := fun h => y ⟨mn,h⟩
      rw [a.trim mn np,a.keep b hm (Or.inl z)]
    exact stable (by omega) (by omega)
  have x := d.cover t (u m ^^ e)
  refine ⟨by omega,?_⟩
  intro i hi
  rw [tailAt,q]
  exact forward b c hi

theorem cross (d : Budget u n B H) (hm : 0<m)
    (a : Next u m p) (b : Mirror u m e) (c : Closes u m p t)
    (ip : i+n≤p) (l : m<i+n) (r : i<p-m) :
    Listed u n B (factor u i n) := by
  have z := overlap b c
  let k := i+n-m
  obtain ⟨le,read⟩ := span (k:=k) d hm (by omega) a b c
    (by dsimp [k];omega) (by dsimp [k];omega) (by dsimp [k]; omega)
  refine ⟨t,u m ^^ e,k,e,by dsimp [k];omega,le,?_⟩
  funext j
  dsimp only [k,factor,window]
  split
  · exact b _ _ (by omega)
  rw [read _ (by have := j.isLt;omega),show m+(i+n-m+j.val-n)=i+j.val by omega]
  simp

theorem reach (g : Generalized u) (d : Budget u n B H) (hn : 1<n)
    (y : Pal u p) (ip : i+n≤p) : Listed u n B (factor u i n) := by
  induction p using Nat.strong_induction_on generalizing i with
  | ind p ih =>
    obtain ⟨m,hm,a⟩ := next_before y (by omega)
    obtain ⟨e,b⟩ := a.2.1
    obtain ⟨t,v⟩ := y
    have mp := a.1
    by_cases l : i+n≤m
    · exact ih m mp a.2.1 l
    by_cases r : i<p-m
    · exact cross d hm a b (g.normal a v) ip (by omega) r
    have q := ih m mp a.2.1 (i:=i-(p-m)) (by omega)
    have eq : factor u i n=(fun j : Fin n => factor u (i-(p-m)) n j ^^ e ^^ t) := by
      funext j
      have := j.isLt
      unfold factor
      rw [← b.shift v (by omega) _ (by omega),show p-m+(i-(p-m)+j.val)=i+j.val by omega]
    rw [eq]
    exact q.translate _ _

end SixN

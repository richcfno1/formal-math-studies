import Credit
namespace SixN

abbrev Size := Bool → Bool → Nat

noncomputable def cap (u : Stream) (n : Nat) (e f : Bool) (d : Nat) : Size :=
  fun x y => n+1-slot u n x y+(if x=e ∧ y=f then d else 0)

def total (B : Size) := both fun f => both fun e => B e f

structure Budget (u : Stream) (n : Nat) (B : Size) (H : Bool → Nat) : Prop where
  cover : ∀ e f, n+1≤slot u n e f+B e f
  extra : ∀ m p e, m<n → n≤p → Next u m p → Mirror u m e → Mirror u p e →
      p-m≤B e (u m ^^ e)
  match_eq : ∀ f, Match u n f (H f)
  fit : ∀ e f, H f≤B e f
  cheap : total B<3*n+both H

variable {u : Stream} {m p n d : Nat} {e f t : Bool} {H : Bool → Nat}

theorem total_eq (u : Stream) (n d : Nat) (e f : Bool) :
    total (cap u n e f d)+both (mass u n)=4*(n+1)+d := by
  have a := limit u n false false
  have b := limit u n true false
  have c := limit u n false true
  have z := limit u n true true
  cases e <;> cases f <;> simp [total,mass,both,cap] <;> omega

theorem Next.same_cut {i j : Nat} (a : Next u m p) (b : Next u i j)
    (l : m<n) (r : n≤p) (s : i<n) (t : n≤j) : m=i ∧ p=j := by
  rcases Nat.lt_trichotomy m i with x|x|x
  · exact (a.2.2.2 _ x (by omega) b.2.1).elim
  · subst i
    rcases Nat.lt_trichotomy p j with y|y|y
    · exact (b.2.2.2 _ (by omega) y a.2.2.1).elim
    · exact ⟨rfl,y⟩
    · exact (a.2.2.2 _ (by omega) y b.2.2.1).elim
  exact (b.2.2.2 _ x (by omega) a.2.1).elim

theorem make_budget (a : Next u m p) (b : Mirror u m e)
    (hm : 0<m) (mn : m<n) (np : n≤p)
    (q : ∀ f, Match u p f (H f))
    (fit : ∀ x y, H y≤cap u n e (u m ^^ e) d x y)
    (sum : n+d+5≤both (mass u p)+both H)
    (w : Mirror u p e → p+1≤n+d) :
    Budget u n (cap u n e (u m ^^ e) d) H := by
  refine ⟨?_,?_,?_,fit,?_⟩
  · intro x y; unfold cap; omega
  · intro i j x li rj h y z
    obtain ⟨rfl,rfl⟩ := a.same_cut h mn np li rj
    have xe := y.unique b hm
    subst x
    have := w z
    rw [cap,a.trim mn np,a.replace b,ite_eq_left ⟨rfl,rfl⟩]
    omega
  · intro x i hi
    rw [tailAt,tailAt,a.trim mn np,a.trim mn np]
    exact q x _ hi
  · have h : mass u n=mass u p := by
      funext x
      rw [mass_eq _ _ x false,mass_eq u p x false,a.trim mn np,a.trim mn np]
    have := total_eq u n d e (u m ^^ e)
    rw [h] at this
    omega

theorem budget (g : Generalized u) (hn : 1<n) : ∃ B H, Budget u n B H := by
  obtain ⟨m,p,hm,mn,np,a⟩ := cut g hn
  obtain ⟨e,b⟩ := a.2.1
  obtain ⟨t,v⟩ := a.2.2.1
  have c := g.normal a v
  by_cases z : t=e
  · subst t
    obtain ⟨H,h⟩ := credit g a.2.1 hm
    have k := h.loop a b hm c
    refine ⟨_,H,make_budget (d:=p+1-n) a b hm mn np k.1 ?_ ?_ (fun _ => by omega)⟩
    · intro x y
      rw [cap,a.trim mn np]
      split
      · obtain ⟨rfl,rfl⟩ := ‹x=e ∧ y=(u m ^^ e)›
        have := k.2.1 x (u m ^^ x)
        omega
      rename_i d
      have r : x≠e ∨ y≠(u m ^^ e) := by
        by_cases u : x=e
        · exact Or.inr (fun f => d ⟨u,f⟩)
        exact Or.inl u
      rw [a.keep b hm r]
      have := h.2.1 x y
      omega
    · have := k.2.2; omega
  · obtain ⟨q,r,s⟩ := a.switch b hm c z (by omega : m≤n-1) (by omega)
    refine ⟨_,_,make_budget (d:=0) a b hm mn np q ?_ (by omega) ?_⟩
    · intro x y
      rw [cap,a.trim mn np]
      have := r x y
      omega
    · intro w
      exact (z (v.unique w (by omega))).elim

end SixN

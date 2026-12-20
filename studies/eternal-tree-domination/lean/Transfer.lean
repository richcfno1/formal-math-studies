import Packing

namespace Guards

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k n : ℕ}

def Near (G : SimpleGraph V) (k : ℕ) (a x u : V) :=
  k < G.dist a u ∧ G.dist x u < G.dist a u

theorem far (h : G.Connected) {p : Post V n} (s : Separated G k p)
    {i j : Fin n} (e : i ≠ j) {z : V} (b : G.dist (p j) z ≤ k) :
    k < G.dist (p i) z := lt_of_not_ge fun a => e (disjoint h s a b)

theorem propagate (h : G.IsTree) {a x u v : V} (t : G.dist a x ≤ k)
    (p : Near G k a x u) (d : G.dist u v ≤ k) :
    G.dist x v ≤ k ∨ Near G k a x v := by
  have q := four h x v a u
  rw [dist_comm (u:=x) (v:=a),dist_comm (u:=v) (v:=a),dist_comm (u:=v) (v:=u)] at q
  unfold Near at *
  omega

theorem crosses (h : G.IsTree) {a x u v : V} (t : G.dist a x ≤ k)
    (p : Near G k a x u) (d : G.dist u v ≤ k) (e : k < G.dist a v) :
    Near G k a x v := by
  rcases propagate h t p d with b|b
  · exact ⟨e,b.trans_lt e⟩
  · exact b

theorem closed (h : G.IsTree) {p : Post V n} (s : Separated G k p)
    (i j : Fin n) {x y u v : V} (t : G.dist (p i) x ≤ k) (b : G.dist (p i) y ≤ k)
    (e : k < G.dist x y) (a : j=i ∨ Near G k (p i) x (p j))
    (r : G.dist (p j) u ≤ k) (m : j=i → u=x) (d : G.dist u v ≤ k) :
    v≠y ∧ (G.dist x v ≤ k ∨ Near G k (p i) x v) := by
  have c : G.dist x v ≤ k ∨ Near G k (p i) x v := by
    by_cases f : j=i
    · rw [m f] at d
      exact Or.inl d
    · exact propagate h t (crosses h t (a.resolve_left f) r (far h.connected s (Ne.symm f) r)) d
  refine ⟨?_,c⟩
  rintro rfl
  unfold Near at c
  omega

theorem impossible {α : Type} [Finite α] (f : α → α) (e : Function.Injective f)
    (S : α → Prop) (x : α) (a : S x) (c : ∀ y, S y → S (f y) ∧ f y ≠ x) : False := by
  let g : {z // S z} → {z // S z} := fun z => ⟨f z.val,(c z.val z.property).1⟩
  have i : Function.Injective g := fun _ _ t => Subtype.ext (e (congrArg Subtype.val t))
  obtain ⟨y,b⟩ := Finite.injective_iff_surjective.mp i ⟨x,a⟩
  exact (c _ y.property).2 (congrArg Subtype.val b)

theorem in_slot (h : G.Connected) {p : Post V n} (s : Separated G k p) {q : Post V n}
    {f : Equiv.Perm (Fin n)} (a : ∀ j, G.dist (p j) (q (f j)) ≤ k)
    {x : V} (u : ∃ l, q l=x) {i : Fin n} (b : G.dist (p i) x ≤ k) : q (f i)=x := by
  obtain ⟨l,rfl⟩ := u
  have t : i=f.symm l := disjoint h s b (by simpa using a (f.symm l))
  rw [t,f.apply_symm_apply]

def Short (G : SimpleGraph V) (k : ℕ) (p : Post V n) :=
  ∀ i x y, G.dist (p i) x ≤ k → G.dist (p i) y ≤ k → G.dist x y ≤ k

theorem short (h : G.IsTree) {p : Post V n} (s : Separated G k p)
    (b : Pairs G k n) : Short G k p := by
  intro i x y t w
  by_contra! e
  obtain ⟨u,v,a,c,d,r,z⟩ := b x y
  obtain ⟨f,hf⟩ := aligned h.connected s a
  obtain ⟨g,hg⟩ := aligned h.connected s c
  have U := in_slot h.connected s hf r t
  have W := in_slot h.connected s hg z w
  let F := f.trans g.symm
  have jump (j) : G.dist (u (f j)) (v (g (F j))) ≤ k := by simpa [F] using d (f j)
  refine impossible F F.injective (fun j => j=i ∨ Near G k (p i) x (p j)) i (Or.inl rfl) ?_
  intro j o
  obtain ⟨ne,q⟩ := closed h s i j t w e o (hf j) (fun he => by rw [he,U]) (jump j)
  have diff : F j ≠ i := fun he => ne (by rw [he,W])
  have l := far h.connected s (Ne.symm diff) (hg (F j))
  have H : Near G k (p i) x (v (g (F j))) := by
    rcases q with q|q
    · exact ⟨l,q.trans_lt l⟩
    · exact q
  have J := far h.connected s (Ne.symm diff) (show G.dist (p (F j)) (p (F j)) ≤ k by simp)
  exact ⟨Or.inr (crosses h t H (by rw [dist_comm]; exact hg (F j)) J),diff⟩

end Guards

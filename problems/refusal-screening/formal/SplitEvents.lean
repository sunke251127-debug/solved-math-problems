import SplitSum

/-! Combinatorial disjointness of the primary and additional events.
j is the first point of the ordering. An additional event identifies its
earlier endpoint, and the other endpoint is the last point of the edge.
No distributional independence is assumed in the disjointness argument. -/
namespace Screening.Split
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {E : Fam α} {T e f : Finset α}
  {C : Finset α → Finset α} {j a v : α} {o : α → ℕ}

structure Tests (E : Fam α) (C : Finset α → Finset α) : Prop where
  avoid : ∀ e ∈ E, Disjoint e (C e)
  meet : ∀ e ∈ E, Meets (E.erase e) (C e)

def Primary (C : Finset α → Finset α) (o : α → ℕ) (e : Finset α) :=
  ∀ a ∈ e, ∀ x ∈ C e, o a < o x

structure Extra (E : Fam α) (C : Finset α → Finset α)
    (j : α) (o : α → ℕ) (e : Finset α) (a v : α) : Prop where
  pair : e = {a,v}
  early : j ∈ C e
  sorted : o j < o a ∧ o a < o v
  missing : ({j,a} : Finset α) ∉ E
  later : ∀ x ∈ C e, x ≠ j → o v < o x
  delay : ∀ x, ({j,x} : Finset α) ∈ E → o v ≤ o x

def Claim (E : Fam α) (C : Finset α → Finset α) (j : α) (o : α → ℕ)
    (e : Finset α) (issue : Option α) : Prop :=
  e ∈ E ∧ match issue with
    | none => Primary C o e
    | some a => ∃ v, Extra E C j o e a v

def Done (o : α → ℕ) (e : Finset α) (time : ℕ) := ∀ x ∈ e, o x ≤ time

def Win (E : Fam α) (j : α) (o : α → ℕ) (e : Finset α) (time : ℕ) :=
  Done o e time ∧ (∀ g ∈ E, ∃ x ∈ g, time ≤ o x) ∧
    ∀ g ∈ E, Done o g time → g=e ∨ (j ∈ g ∧ j ∉ e)

theorem pair_at (c : PairCover E T) (m : f ∈ E) (p : j ∈ f) :
    ∃ x ∈ f, f = {j,x} := by
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (c f m).1
  simp only [mem_insert,mem_singleton] at p
  rcases p with rfl | rfl
  · exact ⟨v,by simp,rfl⟩
  · exact ⟨u,by simp,by rw [pair_comm]⟩

theorem primary_win (c : PairCover E T) (w : Tests E C)
    (m : e ∈ E) (p : Primary C o e) (j : α) :
    ∃ time, Win E j o e time := by
  obtain ⟨u,_,um⟩ := (c _ m).2
  obtain ⟨x,xm,latest⟩ := e.exists_max_image o ⟨u,um⟩
  refine ⟨o x,latest,?_,?_⟩
  · intro g gm
    by_cases eq : g=e
    · exact ⟨x,eq.symm ▸ xm,le_rfl⟩
    · obtain ⟨y,yg,yc⟩ := w.meet e m g (mem_erase.mpr ⟨eq,gm⟩)
      exact ⟨y,yg,(p x xm y yc).le⟩
  · intro g gm d
    left
    by_contra ne
    obtain ⟨y,yg,yc⟩ := w.meet e m g (mem_erase.mpr ⟨ne,gm⟩)
    exact (p x xm y yc).not_ge (d y yg)

theorem extra_win (c : PairCover E T) (w : Tests E C)
    (m : e ∈ E) (p : Extra E C j o e a v) : Win E j o e (o v) := by
  have hit (g : Finset α) (gm : g ∈ E) (ne : g ≠ e) (d : Done o g (o v)) :
      j ∈ g := by
    obtain ⟨y,yg,yc⟩ := w.meet e m g (mem_erase.mpr ⟨ne,gm⟩)
    by_cases eq : y=j
    · exact eq ▸ yg
    · exact ((p.later y yc eq).not_ge (d y yg)).elim
  refine ⟨?_,?_,?_⟩
  · intro x xm
    rw [p.pair,mem_insert,mem_singleton] at xm
    rcases xm with rfl|rfl
    · exact p.sorted.2.le
    · exact le_rfl
  · intro g gm
    by_cases eq : g=e
    · exact ⟨v,by rw [eq,p.pair]; simp,le_rfl⟩
    by_cases d : Done o g (o v)
    · obtain ⟨x,xg,eq'⟩ := pair_at c gm (hit g gm eq d)
      exact ⟨x,xg,p.delay x (eq' ▸ gm)⟩
    · unfold Done at d
      push Not at d
      obtain ⟨x,xg,after⟩ := d
      exact ⟨x,xg,after.le⟩
  · intro g gm d
    by_cases eq : g=e
    · exact Or.inl eq
    · exact Or.inr ⟨hit g gm eq d,fun h => disjoint_left.mp (w.avoid e m) h p.early⟩

omit [LinearOrder α] in
theorem win_unique {u v : ℕ} (em : e ∈ E) (fm : f ∈ E)
    (p : Win E j o e u) (q : Win E j o f v) : e=f := by
  obtain ⟨x,xf,xa⟩ := p.2.1 f fm
  obtain ⟨y,ye,ya⟩ := q.2.1 e em
  have eq := le_antisymm (xa.trans (q.1 x xf)) (ya.trans (p.1 y ye))
  subst v
  rcases p.2.2 f fm q.1 with z | z
  · exact z.symm
  rcases q.2.2 e em p.1 with s | s
  · exact s
  exact (z.2 s.1).elim

theorem claim_win {a : Option α} (c : PairCover E T) (w : Tests E C)
    (p : Claim E C j o e a) : ∃ time, Win E j o e time := by
  obtain ⟨m,p⟩ := p
  cases a with
  | none => exact primary_win c w m p j
  | some x =>
    obtain ⟨v,h⟩ := p
    exact ⟨_,extra_win c w m h⟩

theorem exclusive {x y : Option α} (c : PairCover E T) (w : Tests E C)
    (p : Claim E C j o e x) (q : Claim E C j o f y) : e=f ∧ x=y := by
  obtain ⟨_,p'⟩ := claim_win c w p
  obtain ⟨_,q'⟩ := claim_win c w q
  obtain rfl := win_unique p.1 q.1 p' q'
  refine ⟨rfl,?_⟩
  have incompatible (p : Primary C o e) (a v : α) (q : Extra E C j o e a v) : False :=
    (p a (by rw [q.pair];simp) _ q.early).not_ge q.sorted.1.le
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  cases x <;> cases y
  · rfl
  · obtain ⟨v,h⟩ := q
    exact (incompatible p _ v h).elim
  · obtain ⟨v,h⟩ := p
    exact (incompatible q _ v h).elim
  · rename_i x y
    obtain ⟨u,h⟩ := p
    obtain ⟨v,g⟩ := q
    have a : x ∈ e := by rw [h.pair]; simp
    have b : y ∈ e := by rw [g.pair]; simp
    rw [g.pair,mem_insert,mem_singleton] at a
    rw [h.pair,mem_insert,mem_singleton] at b
    rcases a with rfl | rfl
    · rfl
    rcases b with rfl | rfl
    · rfl
    exact (h.sorted.2.not_ge g.sorted.2.le).elim

/-- A pointwise comparison for a finite outcome space. The masses of
labelled events need only be bounded by the atom carrying them. -/
theorem claim_mass {Ω : Type} (c : PairCover E T) (w : Tests E C)
    (outcomes : Finset Ω) (weight : Ω → ℚ) (pos : ∀ u ∈ outcomes, 0 ≤ weight u)
    (leader : Ω → α) (order : Ω → α → ℕ)
    (labels : Finset (Finset α × Option α))
    (mass : (Finset α × Option α) → Ω → ℚ)
    (pay : ∀ i ∈ labels, ∀ u ∈ outcomes, mass i u ≤ weight u)
    (ok : ∀ i ∈ labels, ∀ u ∈ outcomes,
        mass i u ≠ 0 → Claim E C (leader u) (order u) i.1 i.2) :
    (∑ i ∈ labels, ∑ u ∈ outcomes, mass i u) ≤ ∑ u ∈ outcomes, weight u := by
  rw [sum_comm]
  refine sum_le_sum fun u mu => ?_
  by_cases h : ∃ i ∈ labels, mass i u ≠ 0
  · obtain ⟨i,im,ne⟩ := h
    rw [sum_eq_single_of_mem i im]
    · exact pay i im u mu
    · intro g gm diff
      by_contra gn
      have eq := exclusive c w (ok g gm u mu gn) (ok i im u mu ne)
      exact diff (Prod.ext eq.1 eq.2)
  · have z : ∀ i ∈ labels, mass i u = 0 := by
      intro i im
      by_contra ne
      exact h ⟨i,im,ne⟩
    rw [sum_eq_zero z]
    exact pos u mu

end Screening.Split

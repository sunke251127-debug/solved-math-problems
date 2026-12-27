import ShelfSummary

/-! Counting whole histograms and the size of their largest fibres.
The first definition counts functions on the natural numbers, so
trailing zeroes in a polynomial record are immaterial. -/
namespace Hex.Honey.Grow
open Finset Frontier

def SpectrumCount (k n : ℕ) : Prop :=
  ∃ f : Fin n → ℕ → ℕ, Function.Injective f ∧
    ∀ p, (∃ A, Optimal A k ∧ frequency A=p) ↔ ∃ i, f i=p

def SameClass (k n m : ℕ) : Prop :=
  ∃ f : Fin n → Finset Pt, (∀ i, Optimal (f i) k ∧ (maxima (f i)).card=m) ∧
    (∀ i j, Congruent (f i) (f j) → i=j) ∧ ∀ i j a, frequency (f i) a=frequency (f j) a

variable {T : Shelf} {k n m t : ℕ} {rows : List (ℕ × ℕ)}

theorem Summary.function_count (v : Summary T k n rows)
    (a : ∀ A, Optimal A k → Within (stock T) A) (z : rows.length=t) :
    SpectrumCount k t := by
  rw [← z,← v.size]
  let f (i : Fin (kinds T).length) := Poly.atD ((kinds T).get i)
  refine ⟨f,?_,fun p => ⟨?_,?_⟩⟩
  · intro i j e
    have q : leads k ((kinds T).get i)=leads k ((kinds T).get j) :=
      Prod.ext (congrFun e k) (congrFun e (k+1))
    apply Fin.ext
    apply (v.pairs.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using q
  · rintro ⟨A,x,rfl⟩
    obtain ⟨_,B,y,_,s,_⟩ := v.verified.matching (a A x)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp y
    exact ⟨i,(funext s).symm⟩
  rintro ⟨i,rfl⟩
  obtain ⟨u,m,r⟩ := List.mem_map.mp (List.mem_dedup.mp (List.get_mem (kinds T) i))
  have h := v.verified.each u m
  exact ⟨_,h.1,by unfold f; rw [← r];exact funext h.2.2.bins⟩

theorem Summary.family (v : Summary T k n rows) (e : (m,t) ∈ rows) :
    SameClass k t m := by
  obtain ⟨a,_⟩ := v.row e
  rw [← a.size]
  let f (i : Fin (slice T m).length) := ((slice T m).get i).cells.toFinset
  have each (i) : Within (stock T) (f i) ∧ (maxima (f i)).card=m :=
    v.verified.at_mass.mp ⟨_,List.mem_map_of_mem (List.get_mem _ i),Congruent.refl _⟩
  refine ⟨f,fun i => ⟨(v.verified.matching (each i).1).1,(each i).2⟩,a.sep,fun i j => ?_⟩
  have r := v.rigid (each i).1 (each j).1
  exact r.2.mp (r.1.mp ((each i).2.trans (each j).2.symm))

theorem Summary.fit (v : Summary T k n rows)
    (a : ∀ A, Optimal A k → Within (stock T) A) (d : 0 < t) (e : SameClass k t m) :
    ∃ u, (m,u) ∈ rows ∧ t ≤ u := by
  obtain ⟨f,h,s,_⟩ := e
  have p (i) : Within (stock T) (f i) ∧ (maxima (f i)).card=m :=
    ⟨a _ (h i).1,(h i).2⟩
  obtain ⟨u,w⟩ := v.present (p ⟨0,d⟩).1
  rw [(h _).2] at w
  obtain ⟨l,b⟩ := v.row w
  have y (i) : ∃ j : Fin (slice T m).length,
      Congruent ((slice T m).get j).cells.toFinset (f i) := ((b _).mp (p i)).exists
  choose g hg using y
  have inj : Function.Injective g := by
    intro i j e
    exact s i j ((hg i).symm.trans (e.symm ▸ hg j))
  have c := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_fin,l.size] at c
  exact ⟨_,w,c⟩

theorem Summary.fixed_iff (v : Summary T k n rows)
    (a : ∀ A, Optimal A k → Within (stock T) A) (d : 0 < t) :
    SameClass k t m ↔ ∃ u, (m,u) ∈ rows ∧ t ≤ u := by
  refine ⟨v.fit a d,?_⟩
  rintro ⟨u,w,h⟩
  obtain ⟨f,p,x,y⟩ := v.family w
  exact ⟨f ∘ Fin.castLE h,fun i => p _,fun i j e =>
    Fin.ext (congrArg (@Fin.val u) (x _ _ e)),fun i j => y _ _⟩

end Hex.Honey.Grow
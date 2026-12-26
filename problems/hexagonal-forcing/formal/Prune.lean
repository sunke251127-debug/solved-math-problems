import Clique
namespace Hex.Honey
open Finset
variable {A D : Finset Pt} {p : Pt}

theorem Meets.trim (m : Meets A) (s : Slim A p) : Meets (A.erase p) := by
  intro P step a ha t b hb
  let Q := fun x => if x=p then ∃ r ∈ A.erase p, Adj p r ∧ P r else P x
  have away (x) (h : x ∈ A.erase p) : Q x ↔ P x := by simp [Q,(mem_erase.mp h).1]
  refine (away b hb).mp (m Q ?_ _ (mem_erase.mp ha).2 ((away _ ha).mpr t) _
    (mem_erase.mp hb).2)
  intro u h v g d z
  by_cases e : v=p
  · subst v
    have k := mem_erase.mpr ⟨d.ne,h⟩
    rw [show Q p=(∃ r ∈ A.erase p, Adj p r ∧ P r) by simp [Q]]
    exact ⟨u,k,d.symm,(away _ k).mp z⟩
  have n := mem_erase.mpr ⟨e,g⟩
  apply (away _ n).mpr
  by_cases l : u=p
  · subst u
    simp only [Q,if_pos rfl] at z
    obtain ⟨r,k,j,b⟩ := z
    exact (s _ (mem_erase.mp k).2 _ g j d).elim (fun t => t ▸ b)
      fun t => step _ k _ n t b
  have k := mem_erase.mpr ⟨l,h⟩
  exact step _ k _ n d ((away _ k).mp z)

theorem Flat.trim (h : Flat A) (m : p ∈ A) (s : Slim A p) (n : (A.erase p).Nonempty) :
    Flat (A.erase p) := by
  apply (flat_iff n (h.linked.trim s)).mpr
  obtain ⟨q,a⟩ := n
  obtain ⟨r,b,t⟩ := h.linked.contact m (mem_erase.mp a).2 (mem_erase.mp a).1.symm
  have z : 0 < degreeA (A.erase p) p := degree_pos.mpr ⟨r,mem_erase.mpr ⟨t.ne.symm,b⟩,t⟩
  have g := (s.mono (erase_subset p A)).join_eq (notMem_erase p A) z
  have d := join_chi (disjoint_singleton_left.mpr (notMem_erase p A))
  rw [g,singleton_union,insert_erase m,chi_one,h.chi_eq] at d
  omega

theorem Flat.prune (h : Flat A) (s : D ⊆ A) (n : D.Nonempty)
    (k : ∀ p ∈ A, p ∉ D → Slim A p) : Flat D := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases e : A ⊆ D
    · rwa [Subset.antisymm s e]
    obtain ⟨p,m,a⟩ := not_subset.mp e
    have u : D ⊆ A.erase p := subset_erase.mpr ⟨s,a⟩
    exact ih _ (erase_ssubset m) (h.trim m (k p m a) (n.mono u)) u
      (fun _ r i => (k _ (mem_erase.mp r).2 i).mono (erase_subset ..))

theorem close_to_core (h : Meets A) (s : D ⊆ A) (n : D.Nonempty)
    (k : ∀ p ∈ A, p ∉ D → Slim A p) (m : p ∈ A) (t : p ∉ D) :
    0 < degreeA D p := by
  obtain ⟨b,z⟩ := n
  obtain ⟨q,a,_,g⟩ := (h.short_path (s z) z k p m).resolve_left t
  exact degree_pos.mpr ⟨q,a,g.symm⟩

theorem adj_free {A D : Finset Pt} (d : Disjoint A D) {p : Pt}
    (i : I) (n : p+dir i ∈ A) (h : p+dir i ∉ contact A D) :
    skip (ringBits D p) i=true := by
  have a := disjoint_left.mp d n
  have t (r) (g : Adj (p+dir i) r) : r ∉ D :=
    fun b => h (in_contact.mpr ⟨n,r,b,g⟩)
  have b := t _ (next_adj p i)
  have g : Adj (p+dir i) (p+dir (i-1)) := (adjacent_dir ..).mpr
    (.inr ((show ∀ i : I, i-1+1=i by decide +kernel) _))
  have c := t _ g
  simp [skip,freeAt,ringBits,(show ∀ i : I, i-1+1=i by decide +kernel),a,b,c]

theorem RunsOn.slim {c : Bool} (r : RunsOn A D c) (m : p ∈ contact A D)
    (z : lengthT A D=1) : Slim A p := by
  obtain ⟨g,t⟩ := mem_filter.mp m
  obtain ⟨i,a⟩ := (r.run g t).2.2
  have b (j) (h : p+dir j ∈ A) : j=i+3 ∨ j=i+4 := by
    have u : p+dir j ∉ contact A D := by
      intro k
      have e := card_le_one.mp (le_of_eq (show (contact A D).card=1 from z)) _ m _ k
      exact Adj.ne ⟨j,rfl⟩ e
    exact skip_pair _ _ a (adj_free r.apart j h u)
  rw [slim_mask]
  intro j k x y
  have l := b j ((true_bits ..).mp x)
  have w := b k ((true_bits ..).mp y)
  exact (show ∀ i j k : I, (j=i+3 ∨ j=i+4) → (k=i+3 ∨ k=i+4) →
    j=k ∨ j+1=k ∨ k+1=j by decide +kernel) _ _ _ l w
end Hex.Honey

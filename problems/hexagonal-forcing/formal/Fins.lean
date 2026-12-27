import EndPair

namespace Hex.Honey
open Finset
variable {T R : Finset Pt} {c : Bool} {F : Chart c}

/-- The colours force three specific neighbouring sites on a continued terminal. -/
theorem EndPair.forward (E : EndPair T R F) (N : Narrow T R c) (v : F.f (2,-1) ∈ T) :
    F.f (2,-2) ∈ T ∪ R :=
  (F.beside_fill N.toEndEquality v 3 2 rfl (.inl rfl) E.first).resolve_left (E.edge_blank N)

theorem EndPair.straight (E : EndPair T R F) (N : Narrow T R c) (v : F.f (2,0) ∈ T)
    (n : F.f (1,1) ∉ T) : F.f (2,1) ∈ T ∪ R := by
  have b : F.f (1,1) ∉ R := N.third
    (F.adj (by decide +kernel)) (F.adj (by decide +kernel)) (F.adj (by decide +kernel))
    (F.ne (by decide +kernel)) (F.ne (by decide +kernel)) (F.ne (by decide +kernel))
    E.first E.second v
  exact (F.beside_fill N.toEndEquality v 1 3 rfl (.inr rfl) E.first).resolve_right
    (fun t => (mem_union.mp t).elim n b)

theorem EndPair.beyond (E : EndPair T R F) (N : Narrow T R c) (v : F.f (3,-1) ∈ T)
    (d : F.f (2,0) ∈ T) : F.f (3,-2) ∈ T ∪ R := by
  have b : F.f (2,-1) ∉ R := N.third
    (F.adj (by decide +kernel)) (F.adj (by decide +kernel)) (F.adj (by decide +kernel))
    (F.ne (by decide +kernel)) (F.ne (by decide +kernel)) (F.ne (by decide +kernel))
    E.first d v
  have n : F.f (2,-1) ∉ T := fun t => (E.cap N t).1 d
  exact (F.beside_fill N.toEndEquality v 3 2 rfl (.inl rfl) d).resolve_left
    (fun t => (mem_union.mp t).elim n b)

theorem Narrow.flank (N : Narrow T R c) (r : RunsOn R T c)
    {v x y} (a : v ∈ R) (u : x ∈ T) (w : y ∈ T) (t : Adj v x) (z : Adj v y)
    (ne : x ≠ y) : Adj x y := by
  have e := neighbours_two u w t z ne (N.size v (in_contact.mpr ⟨a,x,u,t⟩))
  obtain ⟨j,g⟩ := (r.run a (degree_pos.mpr ⟨_,u,t⟩)).2.2
  simp only [turn,Bool.and_eq_true,true_bits] at g
  have l (i : I) (m : v+dir i ∈ T) : v+dir i=x ∨ v+dir i=y := by
    have h : v+dir i ∈ nbr v ∩ T := mem_inter.mpr ⟨mem_nbr.mpr ⟨i,rfl⟩,m⟩
    simpa only [e,mem_insert,mem_singleton] using h
  have b := next_adj v j
  rcases l j g.1 with h|h <;> rcases l (j+1) g.2 with k|k <;> rw [h,k] at b
  · exact (b.ne rfl).elim
  · exact b
  · exact b.symm
  · exact (b.ne rfl).elim

theorem EndPair.both (E : EndPair T R F) (N : Narrow T R c) (r : RunsOn R T c)
    (p : F.f (2,0) ∈ T) (q : F.f (0,2) ∈ T) (n : F.f (1,1) ∉ T) : False := by
  have m := mem_union.mp (E.straight N p n)
  have w : F.f (1,2) ∈ T ∨ F.f (1,2) ∈ R := mem_union.mp (E.swap.straight N q n)
  have a : Adj (F.f (2,1)) (F.f (1,2)) := F.adj (by decide +kernel)
  rcases m with m|m <;> rcases w with w|w
  · exact n (N.disk.surround (by
      intro x b
      obtain ⟨i,rfl⟩ := F.back b
      rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
        rfl|rfl|rfl|rfl|rfl|rfl
      · exact m
      · exact w
      · exact q
      · exact E.second
      · exact E.first
      · exact p))
  · exact F.no_adj (by decide +kernel) (N.flank r w q m
      (F.adj (by decide +kernel)) a.symm (F.ne (by decide +kernel)))
  · exact F.no_adj (by decide +kernel) (N.flank r m p w
      (F.adj (by decide +kernel)) a (F.ne (by decide +kernel)))
  · exact N.sparse _ (in_contact.mpr ⟨m,_,p,F.adj (by decide +kernel)⟩) _
      (in_contact.mpr ⟨w,_,q,F.adj (by decide +kernel)⟩) a
end Hex.Honey

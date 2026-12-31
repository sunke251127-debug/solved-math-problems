import CrossCenter

/-! Count any identified sublist and determine both intersections
of the two eleven-parameter classifications. -/
namespace Hex.Honey.Grow
open Finset World
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {S T : Stock} {L : List CenterCase} {r y : CenterCase}
variable {k n m : ℕ} {v u : List ℤ} {A : Finset Pt}

theorem IdentifiesList.rep_sublist (h : IdentifiesList S v k)
    (d : v.Nodup) (e : v.length=n) {P : Finset Pt → Prop} (w : ∀ A, Within S A ↔ P A) :
    ∃ f : Fin n → Finset Pt, Represents P f := by
  have nd : (S.map localKey).Nodup := h.key.symm ▸ d
  rw [← e,← h.size]
  refine ⟨fun i => (S.get i).toFinset,?_⟩
  apply separated_complete
  · intro A B t x
    exact (w B).mp (((w A).mpr x).change t)
  · intro i
    exact (w _).mp ⟨_,List.get_mem _ i,Congruent.refl _⟩
  · intro i j c
    have z : localKey (S.get i)=localKey (S.get j) := by
      rw [local_exact (h.valid _ (List.get_mem _ i)).2,local_exact (h.valid _ (List.get_mem _ j)).2]
      exact c.angular
    apply Fin.ext
    apply (nd.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simp) (hj:=by simp)).mp
    simpa using z
  intro A p
  obtain ⟨B,b,t⟩ := (w _).mpr p
  obtain ⟨i,rfl⟩ := List.get_of_mem b
  exact ⟨i,t⟩

theorem CaseTable.distinct (p : CaseTable L) (l : r ∈ L) (j : y ∈ L)
    (h : r.Family A) (e : y.Family A) : r=y :=
  unique_case p.keys l j ((p.test _ l).key ((p.membership l).mp h))
    ((p.test _ j).key ((p.membership j).mp e))

def CenterCase.Shared (r : CenterCase) (A : Finset Pt) := JointOptimal A 11 ∧ r.Family A

structure Overlap (S T : Stock) (r y : CenterCase) (n m : ℕ) : Prop where
  first : ∀ A, Within S A ↔ r.Shared A
  second : ∀ A, Within T A ↔ y.Shared A
  left : ∃ f : Fin n → Finset Pt, Represents r.Shared f
  right : ∃ f : Fin m → Finset Pt, Represents y.Shared f
  all : ∀ A, JointOptimal A 11 → r.Family A ∨ y.Family A

theorem intersection_counts (h : CaseTable L) (l : r ∈ L) (j : y ∈ L) (z : r≠y)
    (x : IdentifiesList S v 11) (b : IdentifiesList T u 11)
    (d : (v++u).Nodup) (nv : v.length=n) (nu : u.length=m)
    (w : JointCatalogue (S++T) 11 (n+m))
    (q : ∀ D : World, JointOptimal D.A 11 →
      Within S D.A ∧ D.Recognizes r ∨ Within T D.A ∧ D.Recognizes y) :
    Overlap S T r y n m := by
  have casesA (A) (a : JointOptimal A 11) :
      Within S A ∧ r.Family A ∨ Within T A ∧ y.Family A := by
    obtain ⟨M,t⟩ := a.1.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,t⟩
    rcases q D a with ⟨p,g⟩|⟨p,g⟩
    · exact .inl ⟨p,a.1,D,rfl,g⟩
    exact .inr ⟨p,a.1,D,rfl,g⟩
  obtain ⟨a,c,f⟩ := List.nodup_append.mp d
  have sep {A} (g : Within S A) (p : Within T A) : False :=
    f _ (x.contains g) _ (b.contains p) rfl
  have first (A) : Within S A ↔ r.Shared A := by
    constructor
    · intro g
      have t := w.covers.mp (within_union.mpr (.inl g))
      exact ⟨t,((casesA A t).resolve_right fun p => sep g p.1).2⟩
    rintro ⟨t,v⟩
    exact ((casesA A t).resolve_right fun p => z (h.distinct l j v p.2)).1
  have second (A) : Within T A ↔ y.Shared A := by
    constructor
    · intro g
      have t := w.covers.mp (within_union.mpr (.inr g))
      exact ⟨t,((casesA A t).resolve_left fun p => sep p.1 g).2⟩
    rintro ⟨t,v⟩
    exact ((casesA A t).resolve_left fun p => z (h.distinct l j p.2 v)).1
  exact ⟨first,second,x.rep_sublist a nv first,b.rep_sublist c nu second,
    fun A p => (casesA A p).imp And.right And.right⟩

end Hex.Honey.Grow

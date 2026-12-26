import Flat
import Meaning
import Collapse

/-! The order extracted directly from a finite honeycomb and a perfect matching.
Its elements are sets of original vertices. We keep both arrows on matched edges. -/
namespace Hex.Honey
open Finset Relation
open scoped Classical

structure World where
  A : Finset Pt
  M : Pt → Pt → Prop
  flat : Flat A
  pm : Perfect ⟨fun p => p ∈ A, M⟩

namespace World
variable (D : World)

abbrev patch : Patch := ⟨fun p => p ∈ D.A,D.M⟩
abbrev U := verts D.A
abbrev E := edges D.A
abbrev selectedEdge (e : Seg) := D.M e.1 e.2
noncomputable def pairs := D.E.filter D.selectedEdge

theorem inPairs {e : Seg} : e ∈ D.pairs ↔ D.selectedEdge e := by
  rw [pairs,mem_filter]
  exact ⟨And.right,fun g => ⟨(edge_repr ..).mpr (D.pm.adjacent _ _ g),g⟩⟩

theorem named : Named D.patch D.pairs := fun _ _ => D.inPairs

theorem edge_sub {e : Seg} (h : D.selectedEdge e) : e ∈ D.E :=
  (mem_filter.mp (D.inPairs.mpr h)).1

theorem live_iff {v : V} : Live D.patch.C v ↔ v ∈ D.U := (live_repr ..).symm

theorem chosen {v : V} (m : v ∈ D.U) : ∃ e, D.selectedEdge e ∧ net.hit v e := by
  obtain ⟨p,q,f,rfl|rfl⟩ := D.live_iff.mpr m
  · obtain ⟨b,hb⟩ := (D.pm.cover _ _ f).1
    exact ⟨(p,b),hb,Or.inl rfl⟩
  · obtain ⟨a,ha⟩ := (D.pm.cover _ _ f).2
    exact ⟨(a,q),ha,Or.inr rfl⟩

theorem chosen_unique {e d : Seg} (a : D.selectedEdge e) (b : D.selectedEdge d)
    {v : V} (l : net.hit v e) (r : net.hit v d) : e=d := by
  rcases e with ⟨p,q⟩
  rcases d with ⟨s,t⟩
  rcases l with rfl|rfl <;> simp [Net.hit,net,B,W] at r
  · subst s
    exact Prod.ext rfl (D.pm.left _ _ _ a b)
  · subst t
    exact Prod.ext (D.pm.right _ _ _ a b) rfl

def arc (u v : V) :=
  ∃ e ∈ D.E, (net.left e=u ∧ net.right e=v) ∨
    (D.selectedEdge e ∧ net.right e=u ∧ net.left e=v)
abbrev R := ReflTransGen D.arc

theorem arc_sub {u v} (h : D.arc u v) : u ∈ D.U ∧ v ∈ D.U := by
  obtain ⟨e,me,⟨rfl,rfl⟩|⟨_,rfl,rfl⟩⟩ := h
  · exact edges_ends me
  · exact (edges_ends me).symm

theorem reach_sub {u v} (m : u ∈ D.U) (h : D.R u v) : v ∈ D.U := by
  induction h with
  | refl => exact m
  | tail _ a _ => exact (D.arc_sub a).2

theorem via {e : Seg} (m : e ∈ D.E) : D.R (net.left e) (net.right e) :=
  .single ⟨e,m,.inl ⟨rfl,rfl⟩⟩

theorem back {e : Seg} (h : D.selectedEdge e) : D.R (net.right e) (net.left e) :=
  .single ⟨e,D.edge_sub h,.inr ⟨h,rfl,rfl⟩⟩

theorem legal {f : State} : Legal D.patch f ↔ OrderStates D.arc f := by
  constructor
  · rintro ⟨a,b⟩ u v ⟨⟨p,q⟩,m,⟨rfl,rfl⟩|⟨s,rfl,rfl⟩⟩
    · exact a _ _ ((edge_repr ..).mp m)
    · exact fun t => (b p q s).trans t
  · intro g
    refine ⟨fun p q m => monotone_path g (D.via (e:=(p,q)) ((edge_repr ..).mpr m)),?_⟩
    intro p q e
    exact Bool.eq_iff_iff.mpr
      ⟨monotone_path g (D.via (e:=(p,q)) (D.edge_sub e)),monotone_path g (D.back (e:=(p,q)) e)⟩

noncomputable def part (u : V) := D.U.filter fun v => D.R u v ∧ D.R v u
noncomputable def allParts := D.U.image D.part
abbrev Block := ↥D.allParts

variable {D}
theorem mem_part {u v : V} :
    v ∈ D.part u ↔ v ∈ D.U ∧ D.R u v ∧ D.R v u := mem_filter

theorem part_eq {u v : V} (a : D.R u v) (b : D.R v u) : D.part u=D.part v := by
  ext w
  rw [mem_part,mem_part]
  exact and_congr_right fun _ => ⟨fun h => ⟨b.trans h.1,h.2.trans a⟩,
    fun h => ⟨a.trans h.1,h.2.trans b⟩⟩

variable (D)
theorem inhabited : D.U.Nonempty := some_vertex D.flat.non
noncomputable def anyBlock : D.Block :=
  ⟨D.part D.inhabited.choose,mem_image_of_mem _ D.inhabited.choose_spec⟩
noncomputable def lab (v : V) : D.Block :=
  if h : v ∈ D.U then ⟨D.part v,mem_image_of_mem _ h⟩ else D.anyBlock
theorem lab_set {v} (h : v ∈ D.U) : (D.lab v).val=D.part v := by
  simp [lab,h]
theorem lab_mem {v} (h : v ∈ D.U) : v ∈ (D.lab v).val := by
  rw [D.lab_set h,mem_part]
  exact ⟨h,.refl,.refl⟩

theorem labelled {b : D.Block} {v} : v ∈ b.val ↔ v ∈ D.U ∧ D.lab v=b := by
  obtain ⟨b,bm⟩ := b
  obtain ⟨u,m,rfl⟩ := mem_image.mp bm
  constructor
  · intro a
    obtain ⟨h,k,l⟩ := mem_part.mp a
    exact ⟨h,Subtype.ext ((D.lab_set h).trans (part_eq l k))⟩
  · rintro ⟨h,b⟩
    exact b ▸ D.lab_mem h

theorem block_non (b : D.Block) : b.val.Nonempty := by
  obtain ⟨b,bm⟩ := b
  obtain ⟨u,h,rfl⟩ := mem_image.mp bm
  exact ⟨u,mem_part.mpr ⟨h,.refl,.refl⟩⟩

noncomputable def rep (b : D.Block) := (D.block_non b).choose
theorem rep_in (b : D.Block) : D.rep b ∈ b.val := (D.block_non b).choose_spec
theorem rep_active (b : D.Block) : D.rep b ∈ D.U := (D.labelled.mp (D.rep_in b)).1
@[simp] theorem rep_lab (b : D.Block) : D.lab (D.rep b)=b :=
  (D.labelled.mp (D.rep_in b)).2

theorem same {u v} (hu : u ∈ D.U) (hv : v ∈ D.U) :
    D.lab u=D.lab v ↔ D.R u v ∧ D.R v u := by
  constructor
  · intro h
    have z := D.lab_mem hv
    rw [← h,D.lab_set hu] at z
    exact (mem_part.mp z).2
  · rintro ⟨a,b⟩
    exact Subtype.ext (by rw [D.lab_set hu,D.lab_set hv,part_eq a b])

def le (b c : D.Block) := D.R (D.rep b) (D.rep c)
theorem refl (b) : D.le b b := .refl
theorem trans (b c d) (a : D.le b c) (h : D.le c d) : D.le b d :=
  ReflTransGen.trans a h
theorem anti {b c} (a : D.le b c) (h : D.le c b) : b=c := by
  have z := (D.same (D.rep_active b) (D.rep_active c)).mpr ⟨a,h⟩
  simpa only [rep_lab] using z

theorem equiv_rep {u} (h : u ∈ D.U) : D.R u (D.rep (D.lab u)) ∧ D.R (D.rep (D.lab u)) u :=
  (D.same h (D.rep_active _)).mp (D.rep_lab _).symm

theorem by_lab {u v} (hu : u ∈ D.U) (hv : v ∈ D.U) :
    D.le (D.lab u) (D.lab v) ↔ D.R u v :=
  ⟨fun a => (D.equiv_rep hu).1.trans (ReflTransGen.trans a (D.equiv_rep hv).2),
   fun a => (D.equiv_rep hu).2.trans (a.trans (D.equiv_rep hv).1)⟩

theorem order_edge {e} (m : e ∈ D.E) : D.le (D.lab (net.left e)) (D.lab (net.right e)) :=
  (D.by_lab (edges_ends m).1 (edges_ends m).2).mpr (D.via m)
theorem matched {e} (h : D.selectedEdge e) : D.lab (net.left e)=D.lab (net.right e) :=
  let w := edges_ends (D.edge_sub h)
  (D.same w.1 w.2).mpr ⟨D.via (D.edge_sub h),D.back h⟩
end World
end Hex.Honey

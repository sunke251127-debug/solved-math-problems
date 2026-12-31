import CoveRate

/-! The rigid four cells turn a priced marked cut into a long branch. The only remaining checks are disjointness and one local window at its new end. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Shores
variable {C : List Seat}

structure Extension (s : Seat) (E : List Pt) : Prop where
  solid : RigidPatch E.toFinset
  hsub : cap s ⊆ E.toFinset
  touches : Adj (Seat.lo s) (Seat.hi s)
  entry : basePair.toFinset ⊆ E.toFinset
  color : tint s.2=true

theorem Rated.join (a : Rated D) (f : Extension s E)
    (v : ∀ p ∈ turned s D, ∀ q ∈ without E (Seat.cap s), ¬(p=q ∨ Adj p q))
    (g : Pose) (u : Rooms.Piece)
    (p : PrintAt (turned s D ++ without E basePair).toFinset u g)
    (n : (u.1.toFinset.image g.map).card=4) :
    BiEnd (turned s D ++ without E basePair) := by
  have h := a.price.turn s
  rw [f.color] at h
  have e := apart_check v
  rw [without_set] at e
  have d := a.turn s
  have l : (cap s ∪ (E.toFinset \ cap s))=E.toFinset := union_sdiff_of_subset f.hsub
  have m : Flat (cap s) := by
    rw [cap,Seat.cap_set]
    exact flat_pair f.touches
  have b := f.hsub
  have r := f.entry
  have eq : basePair.toFinset ∪ (turned s D ++ without E basePair).toFinset =
      (cap s ∪ (turned s D).toFinset) ∪ (cap s ∪ (E.toFinset \ cap s)) := by
    rw [l,List.toFinset_append,without_set]
    ext p
    simp only [mem_union,mem_sdiff]
    have hp : p ∈ cap s → p ∈ E.toFinset := fun y => b y
    have he : p ∈ basePair.toFinset → p ∈ E.toFinset := fun y => r y
    tauto
  refine ⟨⟨h.extend (l.symm ▸ f.solid) m e (l.symm ▸ r) ?_ eq,from_print p,?_⟩,
    from_binary_print p n⟩
  · rw [List.toFinset_append,without_set]
    have w : Disjoint E.toFinset (turned s D).toFinset :=
      disjoint_patch h.clear e.symm
    exact disjoint_union_right.mpr ⟨w.mono_left r,disjoint_left.mpr (fun _ i y => (mem_sdiff.mp y).2 i)⟩
  rw [eq,l]
  apply Yield.widen _ (show (turned s D).toFinset ⊆ (turned s D ++ without E basePair).toFinset by
    rw [List.toFinset_append];exact subset_union_left)
  refine d.extend subset_union_left ?_
  intro i b j g
  obtain ⟨o,x⟩ := mem_sdiff.mp g
  refine e i b j (mem_sdiff.mpr ⟨(mem_union.mp o).resolve_left x,?_⟩)
  exact fun n => x (mem_union_left _ n)

end Grow.Saddle.Gauge

end Hex.Honey

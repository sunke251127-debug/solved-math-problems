import TrineSeed

/-! A retraction of the new order onto the old one. Over every old
block other than the exit the fibre consists of just that block. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {T : QuotientData h n m d} {R : Matrix m}
  {A S : List Pt} {o p : Pt} {D : World} {x y : Fin m}

namespace TrineCopy
variable (a : TrineCopy T A R o D)
include a

theorem ptr {v : V} (b : Live T.inside v) : D.lab v=oldBlock T D (T.block v) := by
  have e (g) (t : OrderStates D.le g) : g (D.lab v)=g (oldBlock T D (T.block v)) := by
    obtain ⟨f,_,w⟩ := a.read _ t
    obtain ⟨m,n⟩ := T.rep a.ok (T.block v)
    rw [oldBlock,w v b,w _ m,n]
  exact D.law.anti (state_detect D.law (fun g t u => (e g t).symm.trans u))
    (state_detect D.law (fun g t u => (e g t).trans u))

theorem pull {v w : V} (b : v ∈ D.U) (c : w ∈ D.U) (e : D.le (D.lab v) (D.lab w)) :
    R.rel (backLabel T o v) (backLabel T o w) := by
  apply state_detect a.law
  intro f r
  obtain ⟨g,l,t⟩ := a.write f r
  rw [← t v b,← t w c]
  exact l _ _ e

theorem representative (x : Fin m) :
    T.representative x ∈ D.U ∧ backLabel T o (T.representative x)=x := by
  obtain ⟨g,u⟩ := T.rep a.ok x
  exact ⟨a.live _ g,by rw [backLabel,if_pos g,u]⟩

theorem reflects (e : D.le (oldBlock T D x) (oldBlock T D y)) : R.rel x y := by
  obtain ⟨m,u⟩ := a.representative x
  obtain ⟨n,v⟩ := a.representative y
  have h := a.pull m n e
  rwa [u,v] at h

theorem faithful : Function.Injective (oldBlock T D) := by
  intro x y e
  exact a.law.anti (a.reflects (by rw [e];exact D.law.refl _))
    (a.reflects (by rw [e];exact D.law.refl _))

theorem order_iff : D.le (oldBlock T D x) (oldBlock T D y) ↔ R.rel x y := by
  refine ⟨a.reflects,?_⟩
  intro c
  apply state_detect D.law
  intro g s
  obtain ⟨f,l,t⟩ := a.read g s
  obtain ⟨m,u⟩ := T.rep a.ok x
  obtain ⟨n,v⟩ := T.rep a.ok y
  rw [oldBlock,oldBlock,t _ m,t _ n,u,v]
  exact l _ _ c

theorem unique_fibre (away : x≠T.block (B o)) {v : V}
    (e : backLabel T o v=x) : D.lab v=oldBlock T D x := by
  unfold backLabel at e
  split at e
  next w => rw [a.ptr w,e]
  next => exact (away e.symm).elim

theorem extremal (away : x≠T.block (B o)) :
    D.Ends (oldBlock T D x) ↔ First R.rel x ∨ First (Rev R.rel) x := by
  constructor
  · intro d
    exact d.imp (fun h y e => a.faithful (h _ (a.order_iff.mpr e)))
      (fun h y e => a.faithful (h _ (a.order_iff.mpr e)))
  obtain ⟨m,u⟩ := a.representative x
  rintro (h|h)
  · left
    intro b e
    have w := D.rep_active b
    have y := a.pull w m (by rw [D.rep_lab];exact e)
    rw [u] at y
    exact (D.rep_lab b).symm.trans (a.unique_fibre away (h _ y))
  right
  intro b e
  have w := D.rep_active b
  have y := a.pull m w (by rw [D.rep_lab];exact e)
  rw [u] at y
  exact (D.rep_lab b).symm.trans (a.unique_fibre away (h _ y))

theorem original {z : Pt} (b : z ∈ A) : T.inside z := by
  rw [a.sites]
  exact List.mem_toFinset.mpr b

theorem corner_label {z : Pt} (b : z ∈ A) (j : I) :
    D.lab (corner z j)=oldBlock T D (T.block (corner z j)) := by
  apply a.ptr
  rw [a.sites]
  exact (live_repr ..).mp (has_vertex (List.mem_toFinset.mpr b) _)

theorem room_at {z : Pt} (b : z ∈ A) :
    z ∈ D.room (oldBlock T D x) ↔ ∀ j : I, T.block (corner z j)=x := by
  have u := a.inside z (a.original b)
  rw [D.inRoom,and_iff_right u]
  constructor
  · intro g j
    have h := (D.labelled.mp (g (has_corner _ j))).2
    rw [a.corner_label b] at h
    exact a.faithful h
  intro g v b'
  obtain ⟨j,rfl⟩ := mem_corners.mp b'
  exact D.labelled.mpr ⟨has_vertex u j,by rw [a.corner_label b,g]⟩

theorem keep_fork (hk : 3≤k) (best : Optimal D.A k) (away : x≠T.block (B o))
    (s : SixMark R T.block A x S) :
    ∃ t ∈ D.forks 3, t.val=oldBlock T D x ∧ D.room t.val=S.toFinset := by
  let t : D.Gate := ⟨_,D.inTops.mpr ((a.extremal away).mpr (mark_end s))⟩
  have sub : S.toFinset ⊆ D.room t.val := by
    intro z b
    obtain ⟨m,e⟩ := s.2.2 z (List.mem_toFinset.mp b)
    exact (a.room_at m).mpr e
  obtain ⟨c,u,_,_⟩ := D.six_cells hk best.2.2.1 best.2.2.2 t
  have := card_le_card sub
  have := s.2.1
  exact ⟨t,(D.at_fork 3).mpr (by omega),rfl,(eq_of_subset_of_card_le sub (by omega)).symm⟩

end TrineCopy
end Hex.Honey

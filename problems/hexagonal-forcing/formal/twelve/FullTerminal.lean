import DuoSignal
import StarTrace

/-! Both terminal colours can be detected on the final matching, using a reset on their vertices. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

variable {X : Finset Pt} {b : Bool}

theorem side_of_four (hk : 3≤k) (a : Optimal D.A k) (w : SideEnd D.patch X b) :
    ∃ u : D.Gate, X ⊆ D.room u.val ∧ 2≤D.numRegion u ∧ u.val.val=verts X := by
  let f : State := fun v => if v ∈ verts X then b else !b
  have m := w.reset _ (legal_const D.patch (!b)) f (fun _ _ q => if_neg q)
    (fun _ q => if_pos q)
  obtain ⟨y,r⟩ := D.read m
  have s : X ⊆ D.A := fun p x => w.sub p x
  obtain ⟨x,j⟩ := card_pos.mp (by rw [w.size];decide)
  let v := Honey.corner x 0
  have l : v ∈ verts X := mem_verts.mpr ⟨_,j,mem_corners.mpr ⟨_,rfl⟩⟩
  have g : (f ∘ D.rep) (D.lab v)=b := (r v (verts_mono s l)).trans (if_pos l)
  have eq (i) (e : (f ∘ D.rep) i=b) : i=D.lab v := by
    have n : D.rep i ∈ verts X := by
      by_contra q
      simp [f,q] at e
    exact (D.rep_lab i).symm.trans (uniform_block w.same n l)
  have h : D.Ends (D.lab v) := by
    cases b
    · left
      intro i e
      apply eq
      cases a : (f ∘ D.rep) i
      · rfl
      exact (Bool.false_ne_true (g.symm.trans (y _ _ e a))).elim
    right
    intro i e
    exact eq i (y _ _ e g)
  let u : D.Gate := ⟨_,D.inTops.mpr h⟩
  have z : u.val.val=verts X := by
    ext t
    constructor
    · intro d
      obtain ⟨q,e⟩ := D.labelled.mp d
      have n : f t=b := (r _ q).symm.trans ((congrArg (f ∘ D.rep) e).trans g)
      by_contra m
      simp [f,m] at n
    intro d
    exact D.labelled.mpr ⟨verts_mono s d,uniform_block w.same d l⟩
  have d : X ⊆ D.room u.val := by
    intro p o
    refine D.inRoom.mpr ⟨s o,?_⟩
    rw [z]
    exact fun _ q => mem_verts.mpr ⟨_,o,q⟩
  have := (D.six_cells hk a.2.2.1 a.2.2.2 u).2.1
  have := card_le_card d
  have := w.size
  exact ⟨u,d,by omega,z⟩

end Hex.Honey.World

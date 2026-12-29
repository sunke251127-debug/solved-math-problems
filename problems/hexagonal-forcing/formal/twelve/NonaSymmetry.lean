import ChartLimb
import OrderMap
import Junctions

/-! A placement carries the physical block order onto the image order,
with reversal exactly when the colours are interchanged. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {c : Bool} {F : Chart c} {D E : World} {v w : V} {x y : D.Block}
variable (e : E.A=D.A.image F.f)
include e

theorem place_inverse : D.A=E.A.image F.inverse.f := by rw [e,F.unimage]

theorem place_vertex (h : v ∈ D.U) : F.point v ∈ E.U := by
  change F.point v ∈ verts E.A
  rw [e,← F.verts_image]
  exact mem_image_of_mem _ h

theorem place_state {f : E.Block → Bool} (h : OrderStates E.le f) :
    ∃ g, OrderStates D.le g ∧ ∀ v ∈ D.U, g (D.lab v)=recolour c (f (E.lab (F.point v))) := by
  have q : E.patch.C=areaOf (D.A.image F.f) := by rw [← e]
  obtain ⟨m,p⟩ := D.read (F.legal_pull (P:=D.patch) rfl q D.pm E.pm (E.write h))
  exact ⟨_,m,p⟩

theorem place_step (p : v ∈ D.U) (q : w ∈ D.U) (r : D.le (D.lab v) (D.lab w)) :
    if c then E.le (E.lab (F.point w)) (E.lab (F.point v))
    else E.le (E.lab (F.point v)) (E.lab (F.point w)) := by
  have s (f) (h : OrderStates E.le f) :
      recolour c (f (E.lab (F.point v)))=true → recolour c (f (E.lab (F.point w)))=true := by
    obtain ⟨g,t,u⟩ := place_state e h
    rw [← u v p,← u w q]
    exact t _ _ r
  split
  · rename_i b
    apply state_detect E.law
    intro f h z
    have i := s f h
    cases t : f (E.lab (F.point v)) <;> simp [b,z,t,recolour] at i ⊢
  rename_i b
  apply state_detect E.law
  intro f h
  have a : c=false := by simpa using b
  simpa [a,recolour] using s f h

theorem place_same (p : v ∈ D.U) (q : w ∈ D.U) (r : D.lab v=D.lab w) :
    E.lab (F.point v)=E.lab (F.point w) := by
  apply state_separates E.law
  intro f h
  obtain ⟨_,_,u⟩ := place_state e h
  apply (recolour_same (c:=c)).mp
  rw [← u _ p,← u _ q,r]

noncomputable def placedBlock (D E : World) (F : Chart c) (x : D.Block) :=
  E.lab (F.point (D.rep x))

theorem place_lab (p : v ∈ D.U) :
    D.placedBlock E F (D.lab v)=E.lab (F.point v) :=
  place_same e (D.rep_active _) p (D.rep_lab _)

theorem place_restore (x : D.Block) :
    E.placedBlock D F.inverse (D.placedBlock E F x)=x := by
  unfold placedBlock
  rw [place_same (place_inverse e) (E.rep_active _) (place_vertex e (D.rep_active x))
    (E.rep_lab _),F.unpoint,D.rep_lab]

theorem place_recover (x : E.Block) :
    D.placedBlock E F (E.placedBlock D F.inverse x)=x := by
  unfold placedBlock
  rw [place_same e (D.rep_active _) (place_vertex (place_inverse e) (E.rep_active x))
    (D.rep_lab _),F.repoint,E.rep_lab]

noncomputable def placement : D.Block ≃ E.Block where
  toFun := D.placedBlock E F
  invFun := E.placedBlock D F.inverse
  left_inv := place_restore e
  right_inv := place_recover e

theorem place_order (r : D.le x y) :
    if c then E.le (placement e y) (placement e x)
    else E.le (placement e x) (placement e y) :=
  place_step e (D.rep_active x) (D.rep_active y) (by rw [D.rep_lab,D.rep_lab];exact r)

theorem place_end (x : D.Block) (h : D.Ends x) : E.Ends (placement e x) := by
  have b (u v : E.Block) (r : E.le u v) :
      if c then D.le ((placement e).symm v) ((placement e).symm u)
      else D.le ((placement e).symm u) ((placement e).symm v) :=
    place_order (place_inverse e) r
  have j (y) : (placement e).symm y=x → y=placement e x :=
    fun z => by rw [← z,Equiv.apply_symm_apply]
  cases c <;> rcases h with h|h
  · left
    intro y t
    exact j y (h _ (by simpa using b _ _ t))
  · right
    intro y t
    exact j y (h _ (by simpa [Rev] using b _ _ t))
  · right
    intro y t
    exact j y (h _ (by simpa [Rev] using b _ _ t))
  left
  intro y t
  exact j y (h _ (by simpa [Rev] using b _ _ t))

end Hex.Honey.World

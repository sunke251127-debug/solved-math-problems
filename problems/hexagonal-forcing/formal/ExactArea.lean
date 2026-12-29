import OrderEquiv

/-! Matching-independent gate and area identifications. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 90000
variable (D E : World)

noncomputable def gateEquiv (e : D.A=E.A) : D.Gate ≃ E.Gate where
  toFun b := ⟨D.blockEquiv E e b.val,(D.tops_equiv E e _).mpr b.property⟩
  invFun b := ⟨E.blockEquiv D e.symm b.val,(E.tops_equiv D e.symm _).mpr b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem gate_fixed (e : D.A=E.A) (b : D.Gate) :
    (D.gateEquiv E e b).val.val=b.val.val := rfl

theorem room_same (e : D.A=E.A) (b : D.Block) :
    E.room (D.blockEquiv E e b)=D.room b := by
  unfold room
  rw [D.block_fixed,e]

theorem intrinsic_rooms (e : D.A=E.A) (t : D.Gate) :
    E.terminals.set (D.gateEquiv E e t)=D.terminals.set t :=
  D.room_same E e t.val

theorem rest_same (e : D.A=E.A) : D.rest=E.rest := by
  have s : E.terminals.all=D.terminals.all := by
    ext p
    rw [E.terminals.at_all,D.terminals.at_all]
    constructor
    · rintro ⟨u,g⟩
      obtain ⟨t,rfl⟩ := (D.gateEquiv E e).surjective u
      rw [D.intrinsic_rooms] at g
      exact ⟨t,g⟩
    rintro ⟨t,m⟩
    exact ⟨D.gateEquiv E e t,by rw [D.intrinsic_rooms];exact m⟩
  rw [rest,rest,e,s]

private def idZone {X Y : Finset Pt} (e : X=Y) : Zone X ≃ Zone Y where
  toFun i := ⟨i.val,by rw [← e];exact i.property⟩
  invFun i := ⟨i.val,by rw [e];exact i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem idZone_val {X Y : Finset Pt} (e : X=Y) (i : Zone X) :
    (idZone e i).val=i.val := rfl

noncomputable def areaEquiv (e : D.A=E.A) : D.Area ≃ E.Area := idZone (D.rest_same E e)

theorem area_fixed (e : D.A=E.A) (i : D.Area) : (D.areaEquiv E e i).val=i.val :=
  idZone_val (D.rest_same E e) i

end Hex.Honey.World

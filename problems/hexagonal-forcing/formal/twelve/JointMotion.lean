import JointFirst
import DuoTransfer
import PortDegrees
import SizeAlphabet
import GridEquivalence

/-! Transfer of the full label through a grid isometry and a simultaneous arbitrary change of perfect matching. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {E : World} {c : Bool} {F : Chart c}

theorem move_losses_le (e : E.A=D.A.image F.f)
    (h : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k) :
    D.losses.card ≤ E.losses.card := by
  choose f p using place_area e
  refine card_le_card_of_injOn (fun z : D.Area × D.Gate => (f z.1,placedGate e z.2)) ?_ ?_
  · rintro ⟨i,t⟩ m
    exact place_loss e trine_tables h a b (p i) m
  rintro ⟨i,t⟩ _ ⟨j,u⟩ _ m
  have q : f i=f j ∧ placedGate e t=placedGate e u := Prod.mk.inj m
  exact Prod.ext (by_contra (fun l => image_area_ne (p i) (p j) l q.1)) (placed_gate_inj e q.2)

theorem move_mode (e : E.A=D.A.image F.f)
    (hk : 1≤k) (a : Optimal D.A k) (b : Optimal E.A k)
    (m : D.JunctionMode v n q) : E.JunctionMode v n q := by
  by_cases h : 3≤k
  · have l := le_antisymm (move_losses_le e h a b) (move_losses_le (place_inverse e) h b a)
    refine ⟨(place_forks e h a b 3).symm.trans m.1,l.symm.trans m.2.1,?_⟩
    rcases m.2.2 with w|⟨u,i,d,w⟩
    · exact .inl w
    obtain ⟨j,x⟩ := place_area e i
    refine .inr ⟨u,j,?_,(place_degrees e x).1.trans w⟩
    rw [← (Books.labels E h b j).2.2,x,card_image_of_injective _ F.inj,
      (Books.labels D h a i).2.2]
    exact d
  have r := D.no_trine_mode hk a (D.low_forks a hk (by omega)).1
  obtain ⟨rfl,rfl,rfl⟩ := D.unique_mode hk a m r
  exact E.no_trine_mode hk b (E.low_forks b hk (by omega)).1

theorem mode_congruent (e : Congruent A B) (hk : 1≤k) (a : Optimal A k)
    (t : ShowsMode A v n q) : ShowsMode B v n q := by
  obtain ⟨D,rfl,m⟩ := t
  have b := e.convey a
  obtain ⟨_,_,z⟩ := e
  obtain ⟨M,u⟩ := b.2.1
  let E : World := ⟨B,M,flat_iff_holeFree.mpr b.1,u⟩
  exact ⟨E,rfl,move_mode (D:=D) (E:=E) z hk a b m⟩

end Ternary

end Hex.Honey

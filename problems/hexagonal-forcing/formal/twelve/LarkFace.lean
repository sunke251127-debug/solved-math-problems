import LarkPath

/-! A path ending in a tight eight-port leaf is read in every display of the root contact. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {B T : Stock}

def RightEight (T : Stock) : Prop :=
  ∀ ⦃D : World⦄ ⦃j : D.Area⦄ ⦃t : D.Gate⦄, Optimal D.A 10 → D.Binary →
    ∀ x : D.BentNine j t 8, Plate x.tip 8 0 → D.FaceSide j t T x.path.cells

theorem right_eight (read : TailList B T)
    (ways : ∀ s, s=postB ∨ s=postC → SpurList B addP8 s) : RightEight T := by
  intro D j t a b x p
  obtain ⟨q,d,w⟩ := p
  have l := D.eight_leaf (by decide) a (by omega) q d
    (t:=x.post) (by simp [x.edge.own])
  refine ⟨x.path.away b,fun _ _ _ e => ?_⟩
  exact x.path.in_frame b (D.trim_optimal (by decide) a t) e
    (x.path.represents (by decide) a l addP8_checked ways) read

end Books.Reed
end Hex.Honey

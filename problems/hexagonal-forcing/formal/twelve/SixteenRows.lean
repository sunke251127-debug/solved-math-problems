import DirectTips

/-! Eleven possible order-sixteen signatures. A signature records the ports and degree at the unique exceptional area, ordinary leaves and adjacent ordinary leaves. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

abbrev RootData := ℕ × ℕ × ℕ × ℕ

noncomputable def rootData (r : D.Area) : RootData :=
  ((D.figures r).q,(D.joint r).card,(D.tipSet r).card,(D.firstTips r).card)

def rows16 : List RootData :=
  [(4,4,4,3),(6,2,2,0),(6,2,2,1),(6,2,3,1),(6,3,3,1),(6,3,3,2),
   (6,4,4,2),(8,1,1,0),(8,1,2,0),(8,2,2,0),(8,3,3,0)]

theorem eleven_rows : rows16.Nodup ∧ rows16.length=11 := by decide +kernel

theorem in_rows16 (a : Optimal D.A 16) (g : D.gap r=1) :
    D.rootData r ∈ rows16 := by
  obtain ⟨s,v,_⟩ := D.one_root (n:=3) (by decide) a g
  have hz : 2*(D.sinkSet r).card=6+(D.zeroPorts r).card :=
    (D.root_profile (n:=3) (by decide) a g).2.1
  rw [← D.downstream_card] at hz
  obtain ⟨u,w,x⟩ := s.direct_bounds
  have f := D.many_leaves (n:=3) (by decide) a g
  have l := (D.fewest_leaves (n:=3) (by decide) a g).1
  have y := D.root_degrees (n:=3) (by decide) a g
  dsimp only at y
  rcases y with ⟨q,_,d,z,o⟩|⟨q,d,e,z,o⟩|⟨q,d,e,z,o⟩ <;>
    simp [rootData,q,rows16,-Finset.card_eq_zero] <;> omega

end Hex.Honey.World

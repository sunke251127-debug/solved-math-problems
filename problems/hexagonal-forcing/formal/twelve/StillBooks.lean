import TenBalance
import TiltedCores
import MovingBooks

/-! At order ten a colour-preserving mirror can only occur in frame 30. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

open Grow

theorem still_only (h : Exhibits D.A x) (m : HasLabel D.A still) : x=sheet 30 := by
  obtain ⟨g,z,c,t⟩ := (mirror_label (b:=false) h.1).mp m
  let p : D.Wheel :=
    ⟨g,g.mirror_square z (card_pos.mpr D.flat.non) t,by rw [funext g.action];exact t⟩
  rcases symmetric_frame (p:=p) (.inl z) h with e|e|e
  · subst x
    obtain ⟨i,f,r⟩ := odd_region p h central.1
    obtain ⟨_,q,d⟩ := labels D (by decide) h.1 i
    rw [(Prod.mk.inj r).1] at q d
    have w := p.outside_even (by decide) h.1 z c f
    rw [p.mirror_ten mirror_cores (by decide) h.1 q.symm d.symm f z true] at w
    omega
  · subst x
    obtain ⟨i,f,r⟩ := odd_region p h central.2.1
    obtain ⟨_,q,d⟩ := labels D (by decide) h.1 i
    rw [(Prod.mk.inj r).1] at q d
    have w := p.six_parity (by decide) h.1 f q.symm d.symm z c
    contradiction
  exact e

end Hex.Honey.Books

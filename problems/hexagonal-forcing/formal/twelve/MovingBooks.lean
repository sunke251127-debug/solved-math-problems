import FourTurns
import OddBooks

/-! The only frames admitting any nonidentity motion are 4, 6 and 30. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open World PointGroup Census16
open scoped Classical
variable {A B : Finset Pt} {x y : Frame} {u v : Label} {D : World} {i j : D.Area}

def capable (x : Frame) := x=sheet 4 ∨ x=sheet 6 ∨ x=sheet 30

theorem symmetric_frame {p : D.Wheel} (s : moving p) (h : Exhibits D.A x) :
    capable x := by
  rcases (four_candidates h.2.1).resolve_left (no_clash s h) with e|e|e|e
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr e)
  subst x
  obtain ⟨i,f,r⟩ := odd_region p h central.2.2.2
  obtain ⟨j,d⟩ := Prod.mk.inj r
  obtain ⟨_,q,z⟩ := labels D (by decide) h.1 i
  rw [j] at q z
  have y := p.four_spokes (by decide) h.1 f q.symm z.symm s
  rw [d] at y
  contradiction

theorem any_motion (h : Exhibits D.A x) (l : HasLabel D.A u) (n : u≠plain) :
    capable x := by
  have e : Twofold D.A ∨ ParityMotion true D.A D.A := by
    by_contra! v
    exact n (same_label l ((plain_label h.1).mpr v))
  rcases e with ⟨g,m,v⟩|⟨g,m,v⟩
  · let p : D.Wheel := ⟨g,m.twice,by rw [funext g.action];exact v⟩
    exact symmetric_frame (p:=p) (.inr m.switch) h
  let p : D.Wheel :=
    ⟨g,g.mirror_square m (card_pos.mpr D.flat.non) v,by rw [funext g.action];exact v⟩
  exact symmetric_frame (p:=p) (.inl m) h

theorem necessarily_plain (h : Exhibits A x)
    (f : x≠sheet 4) (r : x≠sheet 6) (t : x≠sheet 30) : HasLabel A plain := by
  obtain ⟨M,m⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,m⟩
  obtain ⟨d,b,s,e,y⟩ := grid_complete A
  have z : HasLabel A (d,b,s,e) := y
  by_cases v : (d,b,s,e)=plain
  · exact v ▸ z
  have w := any_motion (D:=D) h z v
  exact (t ((w.resolve_left f).resolve_left r)).elim

end Hex.Honey.Books

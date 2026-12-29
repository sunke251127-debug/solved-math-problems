import SevenScores
import MarkedClip

/-! A statement about a literal list of coordinates, with no assumed matching, quotient or area labelling. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Frontier Grow
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

namespace Census16
variable {D : World} {L : List Pt} {R : Matrix m} {f : V → Fin m}

variable {G : Groups m} {Y : Sheet} {code : World.RootData}

theorem verified (a : Optimal L.toFinset 16) (l : R.legal)
    (c : Charge.Identified L R f) (t : GroupsCheck G L R f)
    (b : ContactCheck G Y f) (g : RootHere G Y) (e : reading G Y=code) :
    HasRow16 L.toFinset code := by
  obtain ⟨M,v⟩ := a.2.1
  let D : World := ⟨L.toFinset,M,flat_iff_holeFree.mpr a.1,v⟩
  obtain ⟨C,h⟩ := c
  obtain ⟨z,w⟩ := inside_groups (D:=D) a l C h rfl t
  have p := ports_at a t w
  have d := (neighbours_read C h w b).complete b a
  have q := d.base a p g
  exact ⟨a,D,rfl,z 0,q,(d.read (D.one_root (n:=3) (by decide) a q).1 p).trans e⟩

theorem from_table {n h d} {T : QuotientData n h m d} {hop}
    (a : Optimal L.toFinset 16) (F : T.Fit) (H : T.lists L)
    (r : R.legal) (j : T.links.accounts R hop) (t : GroupsCheck G L R T.block)
    (b : ContactCheck G Y T.block) (g : RootHere G Y) (e : reading G Y=code) :
    HasRow16 L.toFinset code :=
  verified a r (Charge.identify T hop F.positive H F.shell F.good r j) t b g e

end Census16

end Hex.Honey

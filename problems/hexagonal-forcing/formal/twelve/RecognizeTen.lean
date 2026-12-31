import ReadFingerprint
import BookPartition
import MarkedClip

/-! Read an arbitrary weighted tree out of checked coordinates. Using the short key avoids assuming a canonical matching, orientation or numbering. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Grow Frontier
open scoped Classical
variable {m n : ℕ} {D : World} {R : Matrix m} {L : List Pt}
variable {u v : V} {p : Pt} {f : V → Fin m}
variable {G : Patches n m} {z : Fin n ≃ D.Area} {Y : Readers n m}
variable {φ : D.Block → Fin m} {U : List Pt}
variable {x : Frame}

theorem recognize (a : Optimal L.toFinset 10) (l : R.legal)
    (c : Charge.Identified L R f) (t : Tagged G L U R f)
    (b : SharedCheck G f Y) (v : x ∈ shelf) (e : readKey G Y=key x) :
    Exhibits L.toFinset x := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨L.toFinset,M,flat_iff_holeFree.mpr a.1,m⟩
  obtain ⟨C,h⟩ := c
  obtain ⟨z,j⟩ := get_zones (D:=D) a l C h rfl t
  obtain ⟨g,r,u⟩ := block_names (D:=D) C h
  have d : Decoded z Y g := ⟨r,joint_name j r u b,b.1⟩
  apply by_matching (D:=D) a v
  apply (frame_by_key a v).mpr
  rw [← e]
  apply d.unmarked
  intro i
  rw [j,List.toFinset_card_of_nodup (t.2.2.2.2.1 i).2.1]

theorem from_grid {q p s} {T : QuotientData q p m s} {hop}
    (a : Optimal L.toFinset 10) (F : T.Fit) (H : T.lists L)
    (r : R.legal) (j : T.links.accounts R hop) (t : Tagged G L U R T.block)
    (b : SharedCheck G T.block Y) (v : x ∈ shelf) (e : readKey G Y=key x) :
    Exhibits L.toFinset x :=
  recognize a r (Charge.identify T hop F.positive H F.shell F.good r j) t b v e

end Hex.Honey.Books

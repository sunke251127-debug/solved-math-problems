import TraceAttach
import DuoWitness
import FourPosts

/-! A single finite center table supplies every socket, the varying center cell and four spokes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Grow
variable {A B S X Y Z : Finset Pt} {b c : Bool} {k l : ℕ}
  {P Q : Patch} {p : Pt} {U W : Finset V} {s t : Seat} {M R : Finset Seat}

structure StartSite (P : Patch) (B : Finset Pt) (s : Seat) : Prop where
  disk : Flat (portCells s)
  sub : portCells s ⊆ B
  openPort : UnusedPort P s
  spoke : Spoke P (0,0) (portCells s)

def StarStart := StarStage hubCells.toFinset hubCells.toFinset
    starSites.toFinset starSites.toFinset (0,0) 0

namespace QuotientData
open Frontier
variable {h n m d : ℕ} {L : List Pt} {T : QuotientData h n m d}
    {G : Matrix m} {hop : Fin m → Fin m → Fin d} {i : Fin m}

theorem CenterTable.start_site (z : T.CenterTable L G hop)
    (a : T.Socket (portCells s) i) (b : simple G i (!tint s.2))
    (u : ∀ p ∈ Seat.cap s, p ∈ L) (v : T.SpokeTest L (Seat.cap s) (0,0) s.1) :
    StartSite T.patch L.toFinset s := by
  refine ⟨a.flat,fun _ m => List.mem_toFinset.mpr (u _ (List.mem_toFinset.mp m)),
    ⟨?_,?_⟩,z.spoke v⟩
  · intro f e x r y t
    obtain ⟨g,_,l⟩ := T.read z.good f e
    rw [l x (a.sub x r),l y (a.sub y t),(a.mark _ (a.sub x r)).mp r,(a.mark _ (a.sub y t)).mp t]
  simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths a b

theorem CenterTable.seed (z : T.CenterTable L G hop) (eq : L.toFinset=hubCells.toFinset)
    (x : T.SplitCell L (0,0)) (st : ∀ s ∈ starSites, StartSite T.patch L.toFinset s) :
    StarStart := by
  have y (s) (a : s ∈ starSites.toFinset) := st s (List.mem_toFinset.mp a)
  have w : ∀ s ∈ starSites, ∀ t ∈ starSites, s ≠ t →
      ∀ x ∈ Seat.cap s, ∀ u ∈ Seat.cap t, ¬(x=u ∨ Adj x u) := by decide +kernel
  unfold StarStart
  rw [← eq]
  refine ⟨⟨fun s m => (y s m).sub,fun s m => (y s m).disk,
    fun s m t u d => apart_check (w _ (List.mem_toFinset.mp m) _ (List.mem_toFinset.mp u) d)⟩,
    Subset.rfl,Subset.rfl,z.flat,T.patch,T.toLayout.exact_cells z.layout,
    T.toMesh.physical z.good.valid,⟨z.varies x,fun s m => (y s m).spoke,
      fun s m => (y s m).openPort,fun s m f => (f m).elim⟩,?_⟩
  intro _ _ _ h
  omega

end QuotientData

end Hex.Honey

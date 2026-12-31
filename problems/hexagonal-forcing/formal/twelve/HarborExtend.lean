import HarborSwap
import TrineSeed
import PadShift

/-! An explicit version of the right extension tracks the coordinates of a common suffix independently of the chosen prefix. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores Frontier
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

theorem push_right {P Q : Patch} {h u l : ℕ} {G : Honey.V → Prop}
    (a : FirstTile h k P o) (b : StepTile u l Q G p) :
    FirstTile (h+u) (k+l) (paste P (relocate o Q)) (p+o) := by
  let T := relocate o Q
  have f := shift_perfect o b.perfect
  have left : lineStart T.C o := by
    constructor
    · simpa [T,relocate,shift] using b.first.1
    intro z m
    obtain ⟨x,y⟩ := b.first.2 (z-o) m
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at x y
    omega
  have i : T.M o o := by simpa [T,relocate] using b.input
  have j : T.M (p+o) (p+o) := by simpa [T,relocate] using b.output
  have gap := b.pos
  have seam : Seam P T o := ⟨a.last,left,a.paired,i⟩
  have last : lineEnd (paste P T).C (p+o) := by
    refine ⟨Or.inr (by simpa [T,relocate,shift] using b.last.1),?_⟩
    rintro z (x|x)
    · have := (a.last.2 z x).1
      simp only [Prod.fst_add,Prod.snd_add]
      omega
    obtain ⟨v,w⟩ := b.last.2 (z-o) x
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at v w ⊢
    omega
  exact ⟨Disk.join a.disk (b.disk.translate o) o a.last left,
    seam.perfect a.perfect f,required_paste a.need (b.need.translate o) (b.reset.translate o)
      a.perfect f seam j,last,Or.inr j⟩

def Ready (A : Finset Pt) (h k : ℕ) (o : Pt) :=
  ∃ P, FirstTile h k P o ∧ P.C=areaOf A

def Start (A : Finset Pt) := Ready A 119 14 0

theorem start_of {h n m d : ℕ} {T : QuotientData h n m d} {C : List Pt}
    {M : Matrix m} (s : TrineSeed T C M o 14) (e : h=119) :
    Start (translated C.toFinset (-o)) := by
  subst h
  refine ⟨_,s.tile.origin,?_⟩
  change shift (-o) T.inside=_
  rw [s.sites,shift_area]

theorem Start.bound (a : Start A) : lineEnd (areaOf A) 0 := by
  obtain ⟨P,z,e⟩ := a
  exact e ▸ z.last

theorem Ready.opt {n : ℕ} (a : Ready A (119+35*n) (14+4*n) o) :
    Optimal A (14+4*n) := by
  obtain ⟨P,z,e⟩ := a
  apply z.attains e (by omega)
  rw [formula]
  unfold sizeFormula
  split_ifs <;> omega

def slab := Series.StringB00.cells.toFinset
abbrev rise : Pt := (12,-6)

theorem Ready.extend {h : ℕ} (a : Ready A h k o) :
    Ready (A ∪ translated slab o) (h+35) (k+4) (rise+o) := by
  obtain ⟨P,z,e⟩ := a
  obtain ⟨Q,G,w,r⟩ := Series.StringB00.result
  refine ⟨_,push_right z r,?_⟩
  change union P.C (shift o Q.C)=_
  rw [e,w,shift_area]
  funext p
  exact propext mem_union.symm

theorem Start.opt (a : Start A) : Optimal A 14 := Ready.opt (n:=0) (o:=0) a

theorem front_bound : lineStart (areaOf slab) 0 := by
  obtain ⟨Q,G,e,r⟩ := Series.StringB00.result
  exact e ▸ r.first

end Harbors

end Hex.Honey

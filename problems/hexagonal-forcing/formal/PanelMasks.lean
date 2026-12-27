import FrameReady

/-! Each occupied cell on the left is compared to the closed
neighbourhood on the right. Mask indices need not be injective.
All rejections have separate geometric witnesses. -/
namespace Hex.Honey.Grow
open Finset
structure Panel where
  cells : List Pt
  ix : ℕ
  marks : ℕ
  halo : ℕ

variable {H X Y : List Pt} {x y : Panel} {L R : List Panel} {w : Bool} {s t : Seat}
variable {a b c k h n m : ℕ}

def field (p : Pt) := (p.1+24).toNat+48*(p.2+24).toNat

def Panel.ok (x : Panel) :=
  ∀ p ∈ x.cells, x.marks.testBit (field p)=true ∧ x.halo.testBit (field p)=true ∧
    ∀ i : I, x.halo.testBit (field (p+dir i))=true

def clearPair (x y : Panel) : Bool := (x.marks &&& y.halo) == 0

theorem apart_of_clear (a : x.ok) (b : y.ok) (v : clearPair x y=true) :
    Apart x.cells.toFinset y.cells.toFinset := by
  intro p u q m h
  have z := (a p (List.mem_toFinset.mp u)).1
  have r := (b q (List.mem_toFinset.mp m)).2
  have l : y.halo.testBit (field p)=true := by
    rcases h with rfl|h
    · exact r.1
    obtain ⟨i,e⟩ := h.symm
    exact e ▸ r.2 i
  have t : (x.marks &&& y.halo)=0 := eq_of_beq v
  have d := congrArg (fun n : ℕ => n.testBit (field p)) t
  simp only [Nat.testBit_and,z,l,Bool.and_true,Nat.zero_testBit] at d
  contradiction

def inspect (x y : Panel) (d : ℕ × ℕ) :=
  clearPair x y || bump x.cells y.cells d.1 d.2

def certified (L R : List Panel) (D : List (List (ℕ × ℕ))) :=
  review (fun x => review (inspect x) R) L D

theorem clear_of_apart {D : List (List (ℕ × ℕ))}
    (z : certified L R D=true) (u : x ∈ L) (v : y ∈ R)
    (a : Apart x.cells.toFinset y.cells.toFinset) : clearPair x y=true := by
  obtain ⟨d,e⟩ := reviewed z u
  obtain ⟨p,f⟩ := reviewed e v
  exact (Bool.or_eq_true_iff.mp f).resolve_right (fun h =>
    bumped (X:=x.cells) (Y:=y.cells) (i:=p.1) (j:=p.2) h a)

def layouts (w : Bool) (H : List Pt) (L R : List Panel) : Stock :=
  L.flatMap fun x => (R.filter fun y => (!w || decide (x.ix≤y.ix)) && clearPair x y).map
    fun y => H++x.cells++y.cells

theorem in_layout {B : List Pt} :
    B ∈ layouts w H L R ↔
    ∃ x ∈ L, ∃ y ∈ R, (w=false ∨ x.ix≤y.ix) ∧ clearPair x y=true ∧ B=H++x.cells++y.cells := by
  simp only [layouts,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨x,m,y,⟨r,h,c⟩,e⟩
    exact ⟨x,m,y,r,h,c,e.symm⟩
  rintro ⟨x,m,y,r,h,c,e⟩
  exact ⟨x,m,y,⟨r,h,c⟩,e.symm⟩

end Hex.Honey.Grow

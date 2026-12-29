import ArmCapacity
import CountOnly
import FrontRoot
import TailCheck

/-! Bounding one wing by counts of upper sets after fixing one bit. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
variable {h n m d k : ℕ} {S X L : List Pt} {b c : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {i j : Fin m} {s t : Seat}

variable {K : List (CountRow m)}

def massCheck (R : Matrix m) (K : List (CountRow m)) (i : Fin m) (b : Bool) (k : ℕ) : Bool :=
  K.any fun t => decide (t.free=R.remainder (fullMask m) i b ∧ t.total=k)

theorem side_eq (a : R.legal) (w : R.countTest K=true) (h : massCheck R K i b k=true) :
    ((choices R.rel univ).filter fun I => i ∈ I ↔ b=true).card=k := by
  obtain ⟨t,g,l⟩ := List.any_eq_true.mp h
  obtain ⟨e,y⟩ := of_decide_eq_true l
  have z := R.count_sound a w t g
  rw [e,y,R.smaller a,full_set] at z
  rw [← z,← count_side (R.law a) (mem_univ i) b]
  apply congrArg Finset.card
  ext I
  simp only [mem_filter]

namespace QuotientData
variable (T : QuotientData h n m d)

theorem cap_bound {A B : Finset Pt} {v : V}
    (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (eq : T.inside=areaOf A) (z : v ∈ verts B) (sub : B ⊆ A) (ix : T.block v=i)
    (w : R.countTest K=true) (c : massCheck R K i b k=true) :
    Ceiling A (CapValue B b) k := by
  let J := (choices R.rel univ).filter fun I => i ∈ I ↔ b=true
  let asState : Finset (Fin m) → State := fun I => bits I ∘ T.block
  apply StateBound.of_patch (P:=T.patch) _ eq (T.toMesh.physical a.valid)
  refine ⟨J.image asState,card_image_le.trans (le_of_eq (side_eq law w c)),?_⟩
  intro f u o
  obtain ⟨g,t,l⟩ := T.read a f u
  have r := (T.links.same_states R hop arcs g).mp t
  let I := univ.filter fun i => g i=true
  have y : bits I=g := funext fun i => by simp [bits,I]
  have x : I ∈ J := by
    refine mem_filter.mpr ⟨in_choices.mpr (closed_top.mpr (y.symm ▸ r)),?_⟩
    have e := l v (by rw [eq,← live_repr]; exact verts_mono sub z)
    rw [ix,o v z] at e
    simp [I,e]
  refine ⟨_,mem_image_of_mem asState x,?_⟩
  intro v h
  exact (congrFun y _).trans (l v h).symm

theorem arm_checked (i : Fin m) (R : Matrix m) (hop : Fin m → Fin m → Fin d)
    (K : List (CountRow m)) (L : List Pt) (p : Pt)
    (points : T.toLayout.lists L)
    (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (list : same L (S++X)=true) (mem : p ∈ S) (ix : T.block (corner p 0)=i)
    (w : R.countTest K=true) (q : massCheck R K i true (7*2^k)=true)
    (u : massCheck R K i false (2^k)=true) :
    ArmCap S.toFinset X.toFinset true k := by
  have r := same_iff.mp list
  rw [List.toFinset_append] at r
  have eq := T.toLayout.exact_cells points
  rw [r] at eq
  have z : corner p 0 ∈ verts S.toFinset :=
    mem_verts.mpr ⟨p,List.mem_toFinset.mpr mem,mem_corners.mpr ⟨0,rfl⟩⟩
  exact ⟨T.cap_bound a law arcs eq z subset_union_left ix w q,
    T.cap_bound a law arcs eq z subset_union_left ix w u⟩

end QuotientData
end Hex.Honey

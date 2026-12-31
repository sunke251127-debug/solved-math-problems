import TrineCode
import MarkedClip

/-! Reuse the spectrum certificate to transfer named terminal rooms.
The room sizes in a minimizer make the six listed faces exhaustive. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {h n m d k : ℕ} {A B : List Pt} {R : Matrix m} {f : V → Fin m}
variable {P : Poly} {x y : Fin m}

def JunctionCertificate (A : List Pt) (h : ℕ) (P : Poly) (R : Matrix m) (f : V → Fin m) :=
  Report A h P ∧ Charge.Identified A R f

theorem certify_junction (T : QuotientData h n m d) (R : Matrix m) (hop : Fin m → Fin m → Fin d)
    (rows : List (Row m)) (pos : 0<h) (points : T.toLayout.lists A)
    (shell : T.Correct) (ok : T.Good) (law : R.legal) (paths : T.links.accounts R hop)
    (cert : R.certify P rows=true) (live : 0<Poly.total P) :
    JunctionCertificate A h P R T.block :=
  ⟨validate T R hop rows pos points shell ok law paths cert live,
    Charge.identify T hop pos points shell ok law paths⟩

theorem certified_world (c : JunctionCertificate A h P R f)
    (x : h=H k) (y : Poly.first P=k) :
    ∃ D : World, D.A=A.toFinset ∧ Optimal D.A k ∧ ∃ C : Coding D.A (Fin m) R.rel, C.label=f := by
  obtain ⟨M,w⟩ := c.1.matched
  exact ⟨⟨A.toFinset,M,flat_iff_holeFree.mpr c.1.valid,w⟩,rfl,c.1.best x y,c.2⟩

def SixMark (R : Matrix m) (f : V → Fin m) (A : List Pt) (x : Fin m) (B : List Pt) : Prop :=
  ((∀ y, (R.up y).testBit x.val=false) ∨ (∀ y : Fin m, (R.up x).testBit y.val=false)) ∧
  B.toFinset.card=6 ∧ ∀ u ∈ B, u ∈ A ∧ ∀ j : I, f (corner u j)=x

theorem mark_end (s : SixMark R f A x B) : First R.rel x ∨ First (Rev R.rel) x := by
  rcases s.1 with v|v
  · left
    intro a n
    exact n.resolve_right (fun h => Bool.false_ne_true ((v a).symm.trans h))
  right
  intro a n
  exact (n.resolve_right (fun h => Bool.false_ne_true ((v a).symm.trans h))).symm

namespace World
variable (D : World) (C : Coding D.A (Fin m) R.rel)

theorem named_fork (hk : 3≤k) (a : Optimal D.A k) (e : D.A=A.toFinset)
    (v : C.label=f) (s : SixMark R f A x B) :
    ∃ t ∈ D.forks 3, t.val=D.decoded C x ∧ D.room t.val=B.toFinset := by
  let t : D.Gate := ⟨D.decoded C x,D.inTops.mpr ((D.decoded_end C x).mpr (mark_end s))⟩
  have sub : B.toFinset ⊆ D.room t.val := by
    intro p n
    obtain ⟨u,w⟩ := s.2.2 p (List.mem_toFinset.mp n)
    have b : p ∈ D.A := e.symm ▸ List.mem_toFinset.mpr u
    exact (D.decoded_room C b x).mpr (by rw [v];exact w)
  obtain ⟨c,o,_,_⟩ := D.six_cells hk a.2.2.1 a.2.2.2 t
  have := card_le_card sub
  have := s.2.1
  exact ⟨t,(D.at_fork 3).mpr (by omega),rfl,(eq_of_subset_of_card_le sub (by omega)).symm⟩

end World
end Hex.Honey

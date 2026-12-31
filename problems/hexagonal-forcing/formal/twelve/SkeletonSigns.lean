import SkeletonCuts
import TideSigns

/-! The intrinsic signs are fixed by area sizes and ordinary pairwise adjacency, even at ternary terminals with negative weights. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Skeleton
open Sections Estuary
variable {n m : ℕ} {u : E.Gate} {w : List ℕ}


namespace Iso
variable {s : Iso D E} {U : Finset D.Gate} {V : Finset D.Area}

theorem Along.zero (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (x : i ∈ D.adjacentAreas t) :
    D.valence i t=0 ↔ E.valence (s.f i) u=0 := by
  obtain ⟨U,V,r⟩ := D.tree_cut x
  obtain ⟨W,y,e⟩ := h.volume hk a hn b x r
  rw [← D.stamp_zero hk a x r,← E.stamp_zero hn b ((h _).mp x) y,e]

theorem Along.quiet (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) :
    Shores.quiet D.A (D.room t.val) ↔ Shores.quiet E.A (E.room u.val) := by
  rw [Shores.quiet_iff hk a,Shores.quiet_iff hn b]
  constructor
  · intro v j y
    obtain ⟨i,rfl⟩ := s.f.surjective j
    have m := (h _).mpr y
    exact mt (h.zero hk a hn b m).mpr (v _ m)
  intro v i x
  exact mt (h.zero hk a hn b x).mp (v _ ((h _).mp x))

theorem Along.negative (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (x : i ∈ D.adjacentAreas t) :
    D.valence i t<0 ↔ E.valence (s.f i) u<0 := by
  rw [Shores.loss_location hk a x,Shores.loss_location hn b ((h _).mp x),
    (D.six_cells hk a.2.2.1 a.2.2.2 t).2.1,(E.six_cells hn b.2.2.1 b.2.2.2 u).2.1,
    h.arity,h.quiet hk a hn b,s.cells]

theorem Along.weights (h : s.Along t u) (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (x : i ∈ D.adjacentAreas t) :
    D.valence i t=E.valence (s.f i) u := by
  obtain ⟨p,q,_⟩ := D.debit_fee hk a x
  obtain ⟨v,w,_⟩ := E.debit_fee hn b ((h _).mp x)
  unfold debit at p q v w
  have := h.zero hk a hn b x
  have := h.negative hk a hn b x
  omega

end Iso

end Skeleton

end Hex.Honey.Books

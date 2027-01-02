import ShoreThree
import ShoreRoute
import ShoreLists
import EightLeaf

/-! Completeness reduction for the two equal thirty-three-cell branches. The only remaining checks concern five specific centre clips. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Grow Grow.Saddle.Gauge
variable {Z : Stock}

theorem from_eight (a : Optimal D.A 10) (x : D.JoinAt j i t) (b : Plate i 8 0) :
    D.FaceSide j t addP8 (D.wing j i t) := by
  obtain ⟨p,d,w⟩ := b
  exact D.leaf_side (D.trim_optimal (by decide) a t) x
    (D.eight_leaf (by decide) a (by omega) p d (by simp [x.own])) addP8_checked

theorem six_in (h : Exhibits D.A (sheet 6))
    (routes : OnStock (Route addP8 Z) Grow.matchList) : Within Z D.A := by
  obtain ⟨j,i,r,t,u,x,y,ne,l,w,⟨q,d,e⟩,p,b,m⟩ := three6 h
  obtain ⟨E,n,z⟩ := match_six (D.optimal_compact (by decide) h.1 j) q d
  unfold gap at e
  exact routes _ n D h.1 (by omega) l w ne
    (D.twin_leaves x y ne m (from_eight h.1 x p) (from_eight h.1 y b)) z

theorem covers_six (routes : OnStock (Route addP8 Z) Grow.matchList) :
    ∀ A, OfTree 6 A → Within Z A := by
  intro A h
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact six_in (D:=D) h routes

end Hex.Honey.Books

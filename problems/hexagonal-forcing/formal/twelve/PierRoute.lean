import BudVenue
import NinthCore
import TenMarked
import ReviewP10

/-! The ordered two-leaf reduction at order ten. A four-port hub, five full six-port centres and twenty full eight-port candidates suffice for trees 2, 3 and 5. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Grow Grow.Saddle.Gauge
variable {Z : Stock}

theorem from_ten (a : Optimal D.A 10) (x : D.JoinAt j i t) (b : Plate i 10 0) :
    D.FaceSide j t addP10 (D.wing j i t) := by
  obtain ⟨p,d,w⟩ := b
  exact D.leaf_side (D.trim_optimal (by decide) a t) x
    (D.ten_leaf (by decide) a (by simp [x.own]) p d (by omega) allTenMarks) addP10_checked

theorem third_in (h : Exhibits D.A (sheet 3))
    (routes : OnStock (Venue addP10 add6 Z 2) Grow.matchList) : Within Z D.A := by
  obtain ⟨j,i,r,t,u,x,y,ne,l,w,⟨q,d,e⟩,p,b,m⟩ := three3 h
  obtain ⟨E,n,z⟩ := match_six (D.optimal_compact (by decide) h.1 j) q d
  unfold gap at e
  have o : D.Rates j t u 2 2 := ⟨by omega,x.joint,y.joint,ne,fun _ => l,fun _ => w⟩
  exact routes _ n D h.1 o (D.twin_leaves x y ne m (from_ten h.1 x p) (from_six h.1 y b)) z

theorem fifth_in (h : Exhibits D.A (sheet 5))
    (routes : OnStock (Venue addP8 add6 Z 3) grid8) : Within Z D.A := by
  obtain ⟨j,i,r,t,u,x,y,ne,l,w,⟨q,d,e⟩,p,b,m⟩ := three5 h
  have f := D.region_list (by decide) h.1.2.2.1 h.1.2.2.2 j
  unfold Region.listed at f
  have g := D.optimal_compact (by decide) h.1 j
  have z : (D.sector j).core.card=(D.figures j).z := (D.sector j).bare_card g
  obtain ⟨E,n,v⟩ := D.matched_rim g (by omega) q d level7 gridRun8
  unfold gap at e
  have o : D.Rates j t u 3 2 := ⟨by omega,x.joint,y.joint,ne,fun _ => l,fun _ => w⟩
  exact routes _ n D h.1 o (D.twin_leaves x y ne m (from_eight h.1 x p) (from_six h.1 y b)) v

theorem second_in (h : Exhibits D.A (sheet 2))
    (routes : ∀ s : Seat, s=postB ∨ s=postC → JoinsAt Z hubCells postA s addP8 addP10) : Within Z D.A := by
  obtain ⟨j,i,r,t,u,x,y,ne,l,w,⟨q,d,e⟩,p,b,m⟩ := three2 h
  have a : D.fee j=0 := by have := D.fee_cast (by decide) h.1 j;omega
  have f := (D.standard_away (by decide) h.1 a).resolve_right (fun v => by have := v.1;omega)
  have z := D.separated (by decide : 2≤10) (h.1.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨u',o,g⟩ := D.standard_pair z f x.joint
  have v := (mem_insert.mp (g ▸ y.joint : u ∈ ({t,u'} : Finset D.Gate))).resolve_left ne.symm
  obtain rfl := mem_singleton.mp v
  obtain ⟨s,_,_,r,im,a₁,b₁⟩ := D.hub_form (by decide) h.1 f.1
    (D.at_joint.mp x.joint).1 (D.at_joint.mp y.joint).1 o
  exact (D.twin_leaves x y ne m (from_eight h.1 x p) (from_ten h.1 y b)).locate
    im a₁ b₁ (routes _ r)

theorem covers_two (p : ∀ s : Seat, s=postB ∨ s=postC → JoinsAt Z hubCells postA s addP8 addP10) :
    ∀ A, OfTree 2 A → Within Z A := by
  intro A h
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact second_in (D:=D) h p

theorem covers_three (p : OnStock (Venue addP10 add6 Z 2) Grow.matchList) :
    ∀ A, OfTree 3 A → Within Z A := by
  intro A h
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact third_in (D:=D) h p

theorem covers_five (p : OnStock (Venue addP8 add6 Z 3) grid8) :
    ∀ A, OfTree 5 A → Within Z A := by
  intro A h
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact fifth_in (D:=D) h p

end Hex.Honey.Books

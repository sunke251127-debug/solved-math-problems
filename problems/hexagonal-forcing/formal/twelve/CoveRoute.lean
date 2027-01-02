import CoveClip
import PierRoute

/-! The longer leaf is sent to the first socket of the hub in row 1. -/
namespace Hex.Honey.Books
open Finset World Grow Grow.Saddle.Gauge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {D : World} {i j : D.Area} {t : D.Gate} {Z U V : Stock}

structure Dozens (U V : Stock) : Prop where
  lev : Level 13 pool13
  rows : OnStock (Screen (stock bank6) 6) pool13
  marks : OnStock (AtDozen U) (stock bank6)
  links : TailList U V

theorem from_dozen (p : Dozens U V) (a : Optimal D.A 10) (x : D.JoinAt j i t) (b : Plate i 12 0) :
    D.FaceSide j t V (D.wing j i t) := by
  obtain ⟨q,d,w⟩ := b
  exact D.leaf_side (D.trim_optimal (by decide) a t) x
    (D.dozen_leaf p.lev p.rows (by decide) a (by simp [x.own]) q d (by omega) p.marks) p.links

theorem first_in (l : Dozens U V) (h : Exhibits D.A (sheet 1))
    (routes : ∀ s : Seat, s=postB ∨ s=postC → JoinsAt Z hubCells postA s V add6) : Within Z D.A := by
  obtain ⟨j,r,i,u,t,y,x,un,w,l',⟨q,d,e⟩,b,p,m⟩ := three1 h
  have ne := un.symm
  rw [union_right_comm] at m
  have a : D.fee j=0 := by have := D.fee_cast (by decide) h.1 j;omega
  have f := (D.standard_away (by decide) h.1 a).resolve_right (fun v => by have := v.1;omega)
  have z := D.separated (by decide : 2≤10) (h.1.2.2.1 ▸ D.firm (witness_iff D.A))
  obtain ⟨u',o,g⟩ := D.standard_pair z f x.joint
  have v := (mem_insert.mp (g ▸ y.joint : u ∈ ({t,u'} : Finset D.Gate))).resolve_left ne.symm
  obtain rfl := mem_singleton.mp v
  obtain ⟨s,_,_,r,im,a₁,b₁⟩ := D.hub_form (by decide) h.1 f.1
    (D.at_joint.mp x.joint).1 (D.at_joint.mp y.joint).1 o
  exact (D.twin_leaves x y ne m (from_dozen l h.1 x p) (from_six h.1 y b)).locate
    im a₁ b₁ (routes _ r)

theorem covers_one (l : Dozens U V)
    (p : ∀ s : Seat, s=postB ∨ s=postC → JoinsAt Z hubCells postA s V add6) :
    ∀ A, OfTree 1 A → Within Z A := by
  intro A h
  obtain ⟨M,b⟩ := h.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr h.1.1,b⟩
  exact first_in (D:=D) l h p

end Hex.Honey.Books

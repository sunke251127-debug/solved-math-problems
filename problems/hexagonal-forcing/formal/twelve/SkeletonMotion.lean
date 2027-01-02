import SkeletonReading
import BookMotion

/-! On every optimal drawing, changing the perfect matching or the orientation of the lattice preserves the signed tree. -/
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


theorem near_iff : near D i j ↔ D.AdjArea i j := by
  constructor
  · rintro ⟨h,t,x,y⟩
    have z : 2≤D.numRegion t := by
      rw [← D.area_card]
      exact one_lt_card.mpr ⟨i,x,j,y,h⟩
    exact ⟨h.symm,t,D.at_joint.mpr ⟨D.at_area.mp x,z⟩,D.at_joint.mpr ⟨D.at_area.mp y,z⟩⟩
  rintro ⟨h,t,x,y⟩
  exact ⟨h.symm,t,touches x,touches y⟩

theorem place (z : Congruent D.A E.A) : Nonempty (Iso D E) := by
  obtain ⟨c,F,e⟩ := z
  choose f p using place_area e
  have m : Function.Injective f :=
    fun i j h => by_contra (fun n => image_area_ne (p i) (p j) n h)
  have h : Function.Surjective f := by
    intro j
    obtain ⟨i,w⟩ := place_area (place_inverse e) j
    have r : i.val=(f i).val.image F.inverse.f := by rw [p,F.unimage]
    exact ⟨i,by_contra (fun n => image_area_ne r w n rfl)⟩
  have q (i) : i.val=(f i).val.image F.inverse.f := by rw [p,F.unimage]
  refine ⟨Equiv.ofBijective f ⟨m,h⟩,?_,?_⟩
  · intro i
    change i.val.card=(f i).val.card
    rw [p,card_image_of_injective _ F.inj]
  intro i j
  rw [near_iff,near_iff]
  exact ⟨place_adj_area e (p i) (p j),place_adj_area (place_inverse e) (q i) (q j)⟩

theorem intrinsic (hk : 3≤k) (a : Optimal D.A k)
    (hn : 3≤n) (b : Optimal E.A n) (z : Congruent D.A E.A) :
    CommonTree D E :=
  (Iso.criterion hk a hn b).mpr (place z)

theorem matching (hk : 3≤k) (a : Optimal D.A k) (e : D.A=E.A) : CommonTree D E :=
  intrinsic hk a hk (e ▸ a) (by rw [e];exact Congruent.refl _)

def Same (A B : Finset Pt) :=
  ∃ D E : World, D.A=A ∧ E.A=B ∧ CommonTree D E

theorem graph_iff (hk : 3≤k) (a : Optimal D.A k) (hn : 3≤n) (b : Optimal E.A n) :
    Same D.A E.A ↔ CommonTree D E := by
  refine ⟨?_,fun p => ⟨D,E,rfl,rfl,p⟩⟩
  rintro ⟨D',E',e,v,p⟩
  have x := matching (E:=D) hk (show Optimal D'.A k from e.symm ▸ a) e
  have y := matching (E:=E) hn (show Optimal E'.A n from v.symm ▸ b) v
  obtain ⟨w,P,Q,f⟩ := p
  let L : Ledger := (actualBook P).toList.map Multiset.toList
  have g : stack L=actualBook P := by
    simp [L,stack,← Multiset.map_coe,Multiset.map_map,stripKey]
  exact share (retitle (x:= (w,L)) x ⟨P,g⟩) (retitle y ⟨Q,g.trans f⟩)

end Skeleton

end Hex.Honey.Books

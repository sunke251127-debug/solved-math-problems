import TrineBalance
import NonaMap

/-! Recognising a negative incidence in an order-ten optimum.
It suffices to find three shared ends meeting one area, provided
that some terminal is shared by three areas. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {D E : World} {k : ℕ} {i : D.Area} {t : D.Gate} {c : Bool} {F : Chart c}

theorem ten_branch_loss (a : Optimal D.A 10) (w : (D.forks 3).Nonempty)
    (q : 3≤(D.joint i).card) : D.losses.Nonempty := by
  have hk : 3≤10 := by decide
  obtain ⟨t,m⟩ := w
  obtain ⟨r,p,_⟩ := D.ternary_root hk a m
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have b : 8≤3*(D.figures r).D+(D.figures r).q := by omega
  have h := D.trine_census hk a p
  have d := D.trine_populations hk a p
  have pos := card_pos.mpr (show (D.forks 3).Nonempty from ⟨_,m⟩)
  have f := D.total_surplus hk a (by omega)
  have e := D.local_surplus hk a (by omega) i
  have u := single_le_sum (f:=D.surplusAt) (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_cases n : i ∈ D.hubs
  · rw [if_pos n] at e
    exact D.hub_three_joints hk a n (by omega)
  rw [if_neg n] at e
  omega

theorem ten_loss_iff (T : TrineTables) (a : Optimal D.A 10) :
    D.losses.Nonempty ↔ (D.forks 3).Nonempty ∧ ∃ i, 3≤(D.joint i).card := by
  constructor
  · rintro ⟨⟨i,t⟩,m⟩
    obtain ⟨_,_,_,_,_,_,u,_⟩ := D.ten_negative_tree T a m
    exact ⟨⟨_,(D.loss_arity (by decide) a m).1⟩,i,u.ge⟩
  rintro ⟨w,i,r⟩
  exact ten_branch_loss a w r

theorem extend_zone {p q} (u : p ∈ i.val) (w : q ∈ D.rest) (h : Adj p q) :
    q ∈ i.val := by
  obtain ⟨j,d⟩ := zone_here w
  have e : i=j := (regions D.rest).unique_adj (x:=i) (y:=j) u d h
  exact e.symm ▸ d

variable (e : E.A=D.A.image F.f)
include e

theorem place_rest {p : Pt} (x : p ∈ D.rest) : F.f p ∈ E.rest := by
  have v := D.rest_sub x
  refine mem_sdiff.mpr ⟨e.symm ▸ mem_image_of_mem F.f v,?_⟩
  intro w
  obtain ⟨t,r⟩ := E.terminals.at_all.mp w
  let s := placedGate (place_inverse e) t
  have h : D.room s.val=(E.room t.val).image F.inverse.f :=
    place_room (place_inverse e) t.val
  have y : p ∈ D.room s.val := by
    rw [h]
    exact mem_image.mpr ⟨_,r,F.undo p⟩
  exact (mem_sdiff.mp x).2 (D.terminals.at_all.mpr ⟨s,y⟩)

theorem place_zone (i : D.Area) : ∃ j : E.Area, ∀ p ∈ i.val, F.f p ∈ j.val := by
  obtain ⟨p,m⟩ := (regions D.rest).non i
  obtain ⟨j,u⟩ := zone_here (place_rest e (zone_sub i m))
  refine ⟨j,(regions D.rest).link i (fun q => F.f q ∈ j.val) ?_ p m u⟩
  intro x _ y n h w
  exact extend_zone (D:=E) w (place_rest e (zone_sub i n)) (F.adj h)

theorem place_branch (hk : 3≤k) (a : Optimal D.A k) (b : Optimal E.A k) (i : D.Area) :
    ∃ j : E.Area, (D.joint i).card ≤ (E.joint j).card := by
  obtain ⟨j,r⟩ := place_zone e i
  refine ⟨j,card_le_card_of_injOn (placedGate e) ?_ ?_⟩
  · intro t m
    obtain ⟨u,v⟩ := D.at_joint.mp m
    refine E.at_joint.mpr ⟨(E.split.at_i _ _).mpr ((E.split.adj _ _).mpr ?_),
      by rwa [place_count e hk a b]⟩
    obtain ⟨x,l,y,o,g⟩ := (D.split.adj _ _).mp ((D.split.at_i _ _).mp u)
    refine ⟨_,r x l,F.f y,?_,F.adj g⟩
    change F.f y ∈ E.room (placement e t.val)
    rw [place_room e]
    exact mem_image_of_mem _ o
  intro t _ u _ z
  exact Subtype.ext ((placement e).injective (congrArg Subtype.val z))

theorem place_negative_ten (T : TrineTables) (a : Optimal D.A 10) (b : Optimal E.A 10)
    (h : D.losses.Nonempty) : E.losses.Nonempty := by
  obtain ⟨f,i,m⟩ := (ten_loss_iff T a).mp h
  obtain ⟨j,p⟩ := place_branch e (by decide) a b i
  apply ten_branch_loss b _ (m.trans p)
  exact card_pos.mp ((card_pos.mpr f).trans_le (place_fork_bound e (by decide) a b 3))

end Hex.Honey.World

namespace Hex.Honey
open Finset
set_option autoImplicit false
variable {A B : Finset Pt}

/-- Ten is the first order with a negative incidence. -/
def NegativeTen (A : Finset Pt) := Optimal A 10 ∧ ∃ D : World, D.A=A ∧ D.losses.Nonempty

theorem Congruent.keeps_negative_ten (p : Congruent A B) (T : World.TrineTables)
    (h : NegativeTen A) : NegativeTen B := by
  obtain ⟨a,D,rfl,t⟩ := h
  have u := p.convey a
  obtain ⟨c,F,e⟩ := p
  obtain ⟨M,m⟩ := u.2.1
  let E : World := ⟨B,M,flat_iff_holeFree.mpr u.1,m⟩
  exact ⟨u,E,rfl,World.place_negative_ten (D:=D) (E:=E) e T a u t⟩

end Hex.Honey

import MirrorFence
import HubAxis

/-! A cell on or one step across a hub axis must be in the central clip. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace PairAxes
variable {D} (p : D.PairAxes)

theorem different : p.first.g.chart.f≠p.second.g.chart.f := by
  intro eq
  have z (x) : p.half.g.chart.f x=x := by
    have w := congrFun p.product (p.first.g.chart.f x)
    rw [Function.comp_apply,p.first.invol x,← eq,p.first.invol x] at w
    exact w
  have b := z 0
  rw [Pose.home_point] at b
  have h := z (1,0)
  rw [Pose.action,p.rotate.point,b] at h
  exact (by decide +kernel : (0:Pt)-(1,0)≠(1,0)) h

theorem detect {c : Bool} {F : Chart c} {x : Pt}
    (b : p.first.areaMap i=i) (z : p.second.areaMap i=i)
    (r : D.clip i=hubCells.toFinset.image F.f) (v : NearAxis x) :
    ∃ q : D.Wheel, q.g.mirror=true ∧ q.areaMap i=i ∧
      (F.f x=q.g.chart.f (F.f x) ∨ Adj (F.f x) (q.g.chart.f (F.f x))) := by
  have ax (q : D.Wheel) (m : q.areaMap i=i) (y : q.g.mirror=true) :=
    hub_reflections F y (show hubCells.toFinset.image F.f=
      (hubCells.toFinset.image F.f).image q.g.chart.f by
        rw [← r]
        have e := q.area i
        rw [m] at e
        exact place_clip_eq q.keep e)
  have nz {u : Pt → Pt} (h : ∀ a, p.first.g.chart.f (F.f a)=F.f (u a))
      (k : ∀ a, p.second.g.chart.f (F.f a)=F.f (u a)) : False := by
    apply p.different
    funext y
    obtain ⟨a,rfl⟩ := F.onto y
    exact (h _).trans (k _).symm
  have ok : (∀ a, p.first.g.chart.f (F.f a)=F.f (a.2,a.1)) ∧
      (∀ a, p.second.g.chart.f (F.f a)=F.f (-a.2,-a.1)) ∨
      (∀ a, p.second.g.chart.f (F.f a)=F.f (a.2,a.1)) ∧
      (∀ a, p.first.g.chart.f (F.f a)=F.f (-a.2,-a.1)) := by
    rcases ax _ b p.odd with h|h <;> rcases ax _ z p.even with l|l
    · exact (nz (u:=fun a => (a.2,a.1)) h l).elim
    · exact .inl ⟨h,l⟩
    · exact .inr ⟨l,h⟩
    exact (nz (u:=fun a => (-a.2,-a.1)) h l).elim
  rcases v.close with y|y
  · have m := congrArg F.f y
    rcases ok with ⟨_,l⟩|⟨_,l⟩
    · exact ⟨_,p.even,z,.inl (m.trans (l x).symm)⟩
    exact ⟨_,p.odd,b,.inl (m.trans (l x).symm)⟩
  have m : F.f x=F.f (x.2,x.1) ∨ Adj (F.f x) (F.f (x.2,x.1)) :=
    y.imp (congrArg F.f) (fun h => F.adj h)
  rcases ok with ⟨l,_⟩|⟨l,_⟩
  · exact ⟨_,p.odd,b,by rw [l]; exact m⟩
  exact ⟨_,p.even,z,by rw [l]; exact m⟩

end PairAxes

end Hex.Honey.World

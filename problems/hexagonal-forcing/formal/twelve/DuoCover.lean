import DuoGate
import DuoGeo
import DuoLong
import PanelFit

/-! Necessary global form. Orient the two free contacts by their
roles, with the single six-terminal leaf first. -/
namespace Hex.Honey
open Grow Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000

def TenLayout (S Z : Stock) (R : Triple) :=
  ∃ (B : List Pt) (s t : Seat) (g : Pose), aligned B R.crown g=true ∧
    markFit s R.west g=true ∧ markFit t R.east g=true ∧ JoinsAt Z B s t branch6 S

namespace World
variable (D : World) {i j r : D.Area} {t : D.Gate} {k : ℕ}
    {G : Chart (D.hue t.val)} {c : Bool} {K : Chart c} {B : List Pt} {s : Seat}

theorem at_crown {S : Stock} {Y : Finset Pt} (hk : 3≤k) (a : Optimal D.A k)
    (b : D.crownAt r t=B.toFinset.image K.f) (o : D.Dock i t G)
    (e : G.f=K.f ∘ s.pose.map)
    (l : ∃ X ∈ S, Y=X.toFinset.image G.f)
    (d : Apart (D.crownAt r t \ (D.sector i).sight t) Y) :
    ∃ X ∈ S, Y=(turned s X).toFinset.image K.f ∧
      Apart (B.toFinset \ (Seat.cap s).toFinset) (turned s X).toFinset := by
  obtain ⟨X,m,f⟩ := l
  have z : Y=(turned s X).toFinset.image K.f := by rw [f,e,turned,map_list,image_image]
  have q : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  have h : (D.sector i).sight t=(Seat.cap s).toFinset.image K.f := by
    rw [D.front_pair (D.optimal_compact hk a i) o,e,← q,map_list,image_image]
  refine ⟨X,m,z,?_⟩
  apply Apart.back K
  rwa [image_sdiff _ _ K.inj,← b,← h,← z]

theorem short_across (n : j≠r) (m : t ∈ D.split.neighbors j) (v : t ∈ D.split.neighbors r) :
    Apart (D.crownAt r t \ (D.sector j).sight t) (D.branchBody j t) := by
  apply ((D.body_separated n m v).add D.body_back).symm.sub
  intro p a
  obtain ⟨b,c⟩ := mem_sdiff.mp a
  exact mem_union.mpr ((mem_union.mp b).imp_right fun d => mem_sdiff.mpr ⟨d,c⟩)

namespace TenStar
variable {D} (z : D.TenStar r i t)
include z

theorem total (x y : D.NineArm t i) (n : x.post≠y.post)
    (u : j≠r) (d : j≠i) (m : t ∈ D.split.neighbors j) :
    D.A=D.crownAt r t ∪ D.branchBody j t ∪ x.forkBody y := by
  have a := z.crown.best
  have s := D.optimal_compact (by decide) a j
  obtain ⟨b,h⟩ := z.crown.crown_size
  obtain ⟨o,p⟩ := x.fork_size y (by decide) a n
  have l := (D.at_joint.mp z.crown.linked).1
  have w : D.branchBody j t ⊆ D.A := sdiff_subset.trans (D.clip_card s).1
  have g : Disjoint (D.crownAt r t) (D.branchBody j t) :=
    disjoint_union_left.mpr ⟨(D.body_separated u m l).symm.disj,
      (disjoint_left.mpr (fun _ w => D.body_off w)).symm⟩
  have e : Disjoint (D.crownAt r t) (x.forkBody y) :=
    disjoint_union_right.mpr ⟨x.clear z.apart l,((y.off_parent z.apart l).add y.off_room).symm.disj⟩
  have f : Apart (D.branchBody j t) (x.forkBody y) :=
    (x.far d.symm m).add (y.off_parent d.symm m).symm
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset b w) o)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨e,f.disj⟩),
    card_union_of_disjoint g,h,D.body_count s m,p,
    (D.six_optimal (by decide) a (z.leaf j d u)).2.2.2,a.2.2.2,formula,formula]
  decide

theorem covered {S Z : Stock} (menu : ForkMenu S)
    (p : ∀ R ∈ tripods, TenLayout S Z R) : Within Z D.A := by
  have a := z.crown.best
  have w := D.trim_optimal (by decide) a t
  obtain ⟨F,l⟩ := D.dock_exists (w.small r) (D.at_joint.mp z.crown.linked).1
  obtain ⟨j,b,d,m,q,h⟩ := z.last_side
  obtain ⟨x,y,ne⟩ := z.two_arms
  have u := (D.flat_away (by decide) a z.pos b).1
  have v := (D.atHub.mp z.hub).2
  obtain ⟨R,g,f,⟨G,o,e⟩,K,c,jx⟩ :=
    D.tripod_layout trine_tables.rooms w z.crown.arity l b z.apart d m z.inside u v
  obtain ⟨B,j₁,j₂,P,key,d₁,d₂,z'⟩ := p R g
  have core : D.crownAt r t=B.toFinset.image (F.comp P.chart).f := by
    have eg := same_iff.mp key
    rw [map_list] at eg
    change D.crownAt r t=B.toFinset.image (F.f ∘ P.chart.f)
    rw [z.crown.gets_crown l f,← image_image,funext P.action,eg]
  obtain ⟨U,y₁,e₁⟩ := D.show_dock (w.small j) m
    (D.show_move (D.show_at_triple (w.small j) o e) d₁)
  obtain ⟨V,y₂,e₂⟩ := D.show_dock (w.small i) z.inside
    (D.show_move (D.show_at_triple (w.small i) c jx) d₂)
  obtain ⟨X,xx,dx,bx⟩ := D.at_crown (by decide) a core y₁ e₁
    (six_leaf D (by decide) a q h.1 U y₁) (D.short_across b m l.link)
  obtain ⟨Y,yy,dy,by'⟩ := D.at_crown (by decide) a core y₂ e₂
    (x.fork_list y menu (by decide) a ne V y₂) (x.fork_across y z.apart l.link)
  have apart : Apart (D.branchBody j t) (x.forkBody y) :=
    (x.far d.symm m).add (y.off_parent d.symm m).symm
  rw [dx,dy] at apart
  obtain ⟨L,mem,r⟩ := z' X xx bx Y yy by' (Apart.back (F.comp P.chart) apart)
  exact ⟨L,mem,r.trans ⟨_,F.comp P.chart,by
    rw [z.total x y ne b d m,core,dx,dy,image_union,image_union]⟩⟩

end TenStar
end World

theorem cover_negative_ten {S Z : Stock} (menu : ForkMenu S)
    (p : ∀ R ∈ tripods, TenLayout S Z R)
    {A : Finset Pt} (a : NegativeTen A) : Within Z A := by
  obtain ⟨h,D,rfl,⟨i,t⟩,m⟩ := a
  obtain ⟨_,z⟩ := D.ten_star h m
  exact z.covered menu p

end Hex.Honey

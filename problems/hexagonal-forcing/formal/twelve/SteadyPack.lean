import PortQueue
import ChartLimb

/-! A fixed price variant of the list gluing lemma. It is useful when the four outer pieces have an unconditional bound. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}

structure Steady (A : Finset Pt) (L : List Opening) (k h : ℕ) : Prop where
  flat : Flat A
  size : A.card=h
  far : L.Pairwise (fun p q => Apart p.1 q.1)
  witness : ∃ P : Patch, P.C=areaOf A ∧ Perfect P ∧
    (∀ p ∈ L, PortReady A P p) ∧
    ∀ f, Legal P f → HeldAt P (rimOf L) k f

variable {L : List Opening} {p : Opening} {h d : ℕ} {v : V}

theorem Steady.attach (a : Steady A (p::L) k h)
    (b : Limb p.1 X p.2 n) (r : X.card=d)
    (away : Apart (A \ p.1) X) : Steady (A ∪ X) L (k+n) (h+d) := by
  obtain ⟨P,l,f,w,cost⟩ := a.witness
  obtain ⟨Q,y,g,t,bound⟩ := b.witness
  obtain ⟨sep,pairs⟩ := List.pairwise_cons.mp a.far
  have u := w p List.mem_cons_self
  have meet := CommonDisk.meet u.flat u.sub away
  have join := meet.overlap_at l y f g u.held t
  have eq : A ∪ (p.1 ∪ X)=A ∪ X := by rw [← union_assoc,union_eq_left.mpr u.sub]
  have flat := meet.join a.flat b.flat
  have oe := overlay_cells (U:=verts p.1) l y
  rw [eq] at flat oe
  have next (q : Opening) (m : q ∈ L) : PortReady A P q := w _ (List.mem_cons_of_mem p m)
  have live (q : Opening) (m : q ∈ L) (v) (z : v ∈ verts q.1) : Live P.C v := by
    rw [l,← live_repr]
    exact verts_mono (next q m).sub z
  refine ⟨flat,?_,pairs,_,oe,join.perfect,?_,?_⟩
  · rw [card_union_of_disjoint (disjoint_patch b.clear away),a.size,r]
  · intro q m
    have v := next q m
    exact ⟨v.flat,v.sub.trans subset_union_left,
      join.hold_next v.held (live _ m) (sep q m).vertices,
      join.permit_next v.permit (live _ m) (sep q m).vertices⟩
  intro f e W small
  obtain ⟨l₁,l₂⟩ := join.legal.mp e
  have u₀ := cost f l₁
  rw [rimOf] at u₀
  have t₀ : FreeAt Q (verts p.1) p.2 n f := bound f l₂
  refine join.add_at e u.permit u₀ t₀ ?_ ?_ W small
  · intro v m
    obtain ⟨q,s,z⟩ := mem_port_rim.mp m
    exact live _ s v z
  rw [disjoint_left]
  intro v m z
  obtain ⟨q,s,x⟩ := mem_port_rim.mp z
  exact disjoint_left.mp (sep q s).vertices m x

theorem Steady.close (a : Steady A [] k h) (p : 1≤k)
    (c : h=H k) : Optimal A k := by
  obtain ⟨P,l,f,_,cost⟩ := a.witness
  refine needed_optimum p (a.size.trans c) a.flat l f ?_
  intro g t S small
  obtain ⟨v,w,z,d,_⟩ := cost g t S small
  exact ⟨v,w,z,d⟩


def Bundle (fixed : Bool) (A : Finset Pt) (L : List Opening) (k h : ℕ) :=
  if fixed then Steady A L k h else MultiCredit A L k h

def ArmPrice (fixed : Bool) (S X : Finset Pt) (b : Bool) (n : ℕ) :=
  if fixed then Limb S X b n else BranchCredit S X b n

variable {b fixed : Bool}

theorem Bundle.attach (a : Bundle fixed A (p::L) k h)
    (u : ArmPrice fixed p.1 X p.2 n) (r : X.card=d)
    (away : Apart (A \ p.1) X) : Bundle fixed (A ∪ X) L (k+n) (h+d) := by
  cases fixed
  · exact MultiCredit.attach a u r away
  exact Steady.attach a u r away

theorem Bundle.close (a : Bundle fixed A [] k h) (w : 1≤k) (s : h=H k) :
    Optimal A k := by
  cases fixed
  · exact MultiCredit.close a w s
  exact Steady.close a w s

theorem ArmPrice.move (a : ArmPrice fixed S X b n) (g : Pose) :
    ArmPrice fixed (S.image g.map) (X.image g.map) (recolour (!tint g.turn) b) n := by
  rw [← funext g.action]
  cases fixed
  · exact g.chart.branch_map a
  exact g.chart.limb_map a

end Hex.Honey

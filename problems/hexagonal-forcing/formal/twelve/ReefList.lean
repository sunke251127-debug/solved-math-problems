import ReefSign
import ReefCode
import CliffRack
import CrestList

/-! A unified two-branch certificate for the genuine seven-port centre and the six-port centre with its smallest side already included. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Reef
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

theorem list (c : HalfCredit D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 3)
    (l : Cart D s add6 3 22 5 L) (r : Cliff.Whole D t M)
    (o : Posts D s) (p : Posts D t) (z : Signal a D s t) (w : D.toFinset.card=27)
    (v : Charted false L M n 0) (u : FixedOrder D s t) :
    Swift.Detailed (OfTree a) 22 35 D add6 addW ⟨(s,t),layouts false D L M,tally n 0 identity⟩ := by
  refine Swift.Lined.listed ⟨l.keys,r.old.keys,u,?_⟩ l.screen r.old.screen v
  intro x i y j h
  have ab := apart_of_clear (l.board.basic _ i).1 (r.old.board.basic _ j).1 h
  have d := Trio.common_arm l i
  have e := r.old.arm j
  have ok : Optimal (D.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset) 10 :=
    c.fork (l.board.fit _ i) (r.old.board.fit _ j) d.far e.far ab (by decide)
      (by rw [w,d.length,e.length,formula];decide)
  have m := o.slot.ray c.lsub c.separate d.hooks d.far e.far ab d.linked
  have g := p.slot.ray c.rsub c.separate.symm e.hooks e.far d.far ab.symm e.linked
  have f := (r.tip _ j).limb c.rsub e.far ab.symm
  rw [union_right_comm] at g f
  have lx : (cap s ∪ x.cells.toFinset).card=24 := by
    rw [card_union_of_disjoint (Disjoint.mono_left c.lsub d.free),o.2.2.2.2,d.length]
  have ly : (cap t ∪ y.cells.toFinset).card=37 := by
    rw [card_union_of_disjoint (Disjoint.mono_left c.rsub e.free),p.2.2.2.2,e.length]
  have left : Yield (D.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset)
      (cap s ∪ x.cells.toFinset) 24 1 := by
    refine ⟨{cap s ∪ x.cells.toFinset},by simp,?_⟩
    intro K h₀
    obtain rfl := mem_singleton.mp h₀
    exact ⟨m.here lx,Subset.refl _⟩
  have h₁ := card_pos.mpr ⟨_,g.here ly⟩
  have h₂ := (left.sum f (disjoint_union_left.mpr
    ⟨Disjoint.mono_left c.lsub e.free,ab.disj⟩) (by decide)).count
  obtain ⟨b₁,b₂,t₁,t₂⟩ := identify ok
  have loc := trace_of_pair m g c.one.non c.two.non c.separate.disj c.lsub
    d.free e.free lx ly f (b₁ h₁)
  rw [List.toFinset_append,List.toFinset_append]
  rcases z with ⟨rfl,sign⟩|⟨rfl,sign⟩
  · have mark := aggregate sign (l.ends _ i) (r.old.bundle.ends _ j)
      c.lsub c.rsub d.far e.far ab (by decide)
    exact ⟨t₁.mp ⟨h₁,h₂,mark⟩,loc (b₂ (.inl mark))⟩
  have mark := retain sign d.far e.far
  exact ⟨t₂.mp ⟨h₁,h₂,mark⟩,loc (b₂ (.inr mark))⟩

end Grow.Saddle.Gauge.Reef
end Hex.Honey

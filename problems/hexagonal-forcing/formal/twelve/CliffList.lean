import CliffRead
import CliffRack
import CliffOrder

/-! For paired 29- and 37-cell sides, prove the required order and rule out every repeated representative. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Cliff
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}
variable {C : List Seat} {f : ℕ}

theorem list (tag : (a=11 ∧ m=2 ∧ f=6) ∨ (a=25 ∧ m=7 ∧ f=1) ∨
    (a=26 ∧ m=24 ∧ f=1) ∨ (a=31 ∧ m=16 ∧ f=1))
    (c : Credit D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 3)
    (l : Rack D s P m f L) (r : Whole D t M)
    (z : Buds D D.toFinset 6 C) (d : s ∈ C) (e : t ∈ C) (w : D.toFinset.card=22)
    (v : Charted false L M n 0) (u : FixedOrder D s t) :
    Listed (OfTree a) 27 35 D P addW ⟨(s,t),layouts false D L M,tally n 0 identity⟩ := by
  refine Indexed.listed ⟨l.keys,r.old.keys,u,?_⟩ l.screen r.old.screen v
  intro x i y j h
  have ab := apart_of_clear (l.board.basic _ i).1 (r.old.board.basic _ j).1 h
  have l₀ := l.arm i
  have r₀ := r.old.arm j
  have ok : Optimal (D.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset) 10 :=
    c.fork (l.board.fit _ i) (r.old.board.fit _ j) l₀.far r₀.far ab (by decide)
      (by rw [w,l₀.length,r₀.length,formula];decide)
  have o := (z.2.2.1 _ d).1
  have p := (z.2.2.1 _ e).1
  have l₁ := o.slot.ray c.lsub c.separate l₀.hooks l₀.far r₀.far ab l₀.linked
  have r₁ := p.slot.ray c.rsub c.separate.symm r₀.hooks r₀.far l₀.far ab.symm r₀.linked
  rw [union_right_comm] at r₁
  have g : (cap s ∪ x.cells.toFinset).card=29 := by
    rw [card_union_of_disjoint (Disjoint.mono_left c.lsub l₀.free),o.2.2.2.2,l₀.length]
  have q : (cap t ∪ y.cells.toFinset).card=37 := by
    rw [card_union_of_disjoint (Disjoint.mono_left c.rsub r₀.free),p.2.2.2.2,r₀.length]
  have h₁ := card_pos.mpr ⟨_,l₁.here g⟩
  have h₂ := card_pos.mpr ⟨_,r₁.here q⟩
  rw [List.toFinset_append,List.toFinset_append]
  obtain ⟨b,t₁,t₂,t₃,t₄,_⟩ := paired ok
  refine ⟨?_,make_pair l₁ r₁ c.one.non c.two.non c.separate.disj l₀.free r₀.free g q
    ((card_union_le _ _).trans b),l₀.length,r₀.length,by decide⟩
  rcases tag with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have k := aggregate (z.two (n:=4) d e) (l.pack.ends _ i) (r.old.bundle.ends _ j)
      c.lsub c.rsub l₀.far r₀.far ab (by decide)
    exact t₁.mp ⟨h₁,h₂,k⟩
  · exact t₂.mp ⟨h₁,h₂,((l.pack.ends _ i).limb c.lsub l₀.far ab).count⟩
  · have k := (l.pack.ends _ i).limb c.lsub l₀.far ab
    have q' := (r.tip _ j).limb c.rsub r₀.far ab.symm
    rw [union_right_comm] at q'
    exact t₃.mp ⟨h₁,h₂,(k.sum q' ab.disj (by decide)).count⟩
  exact t₄.mp ⟨h₁,h₂,((l.pack.ends _ i).limb c.lsub l₀.far ab).count⟩

end Grow.Saddle.Gauge.Cliff
end Hex.Honey

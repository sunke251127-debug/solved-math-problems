import LarkMark

/-! Classify, prove optimality, and orient a pair with a long right branch from the local checks alone. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Saddle.Gauge.Heron
open Shores Books
variable {A B S T X Y : Finset Pt} {D E : List Pt} {s t : Seat}
  {L M N : List Panel} {x y : Panel} {P Q Z : Stock} {a m n i j u v : ℕ}

variable {C : List Seat} {f : ℕ}

theorem row8
    (c : HalfCredit D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 2)
    (l : Cart D s P 3 22 5 L) (r : Rack D t Q M)
    (z : Buds D D.toFinset 5 C) (d : s ∈ C) (e : t ∈ C) (w : D.toFinset.card=18)
    (v : Charted false L M n 0) (u : FixedOrder D s t) :
    Listed (OfTree 8) 22 44 D P Q ⟨(s,t),layouts false D L M,tally n 0 identity⟩ := by
  refine Straight.listed ⟨l.keys,r.keys,u,?_⟩ l.screen r.screen v
  intro x i y j h
  have ab := apart_of_clear (l.board.basic _ i).1 (r.board.basic _ j).1 h
  have a := Trio.common_arm l i
  have b := r.arm j
  have ok : Optimal (D.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset) 10 :=
    c.fork (l.board.fit _ i) (r.board.fit _ j) a.far b.far ab (by decide)
      (by rw [w,a.length,b.length,formula];decide)
  obtain ⟨m,f,g,p⟩ := marks a b (z.2.2.1 _ d).1 (z.2.2.1 _ e).1 c.lsub c.rsub
    c.separate ab (r.gift.tip _ j) (.inl rfl) ok
  rw [List.toFinset_append,List.toFinset_append]
  exact ⟨(recognize ok).2.2.2.1.mp ⟨f,g,p⟩,m⟩

theorem rowS (tag : (a=9 ∧ m=2 ∧ f=4) ∨ (a=18 ∧ m=7 ∧ f=1))
    (c : Credit D.toFinset (cap s) (cap t) (tint s.2) (tint t.2) 3)
    (l : Trio.Short D s P m f L) (r : Rack D t Q M)
    (z : Buds D D.toFinset 6 C) (d : s ∈ C) (e : t ∈ C) (w : D.toFinset.card=22)
    (v : Charted false L M n 0) (u : FixedOrder D s t) :
    Listed (OfTree a) 18 44 D P Q ⟨(s,t),layouts false D L M,tally n 0 identity⟩ := by
  refine Straight.listed ⟨l.keys,r.keys,u,?_⟩ l.screen r.screen v
  intro x i y j h
  have ab := apart_of_clear (l.basic _ i).1 (r.board.basic _ j).1 h
  have l₀ := l.arm i
  have r₀ := r.arm j
  have ok : Optimal (D.toFinset ∪ x.cells.toFinset ∪ y.cells.toFinset) 10 :=
    c.fork (l.pack.fit _ i) (r.board.fit _ j) l₀.far r₀.far ab (by decide)
      (by rw [w,l₀.length,r₀.length,formula];decide)
  obtain ⟨u₀,h₁,h₂,h₃⟩ := marks l₀ r₀ (z.2.2.1 _ d).1 (z.2.2.1 _ e).1
    c.lsub c.rsub c.separate ab (r.gift.tip _ j) (.inr rfl) ok
  rw [List.toFinset_append,List.toFinset_append]
  refine ⟨?_,u₀⟩
  rcases tag with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have k := aggregate (z.two (n:=4) d e) (l.pack.ends _ i) (r.gift.nine _ j)
      c.lsub c.rsub l₀.far r₀.far ab (by decide)
    exact (recognize ok).2.2.2.2.1.mp ⟨h₁,h₂,h₃,k⟩
  have k := ((l.pack.ends _ i).limb c.lsub l₀.far ab).count
  exact (recognize ok).2.2.2.2.2.mp ⟨h₁,h₂,h₃,k⟩

end Grow.Saddle.Gauge.Heron
end Hex.Honey

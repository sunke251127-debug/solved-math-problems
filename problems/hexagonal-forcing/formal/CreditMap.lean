import Credit

namespace Hex.Honey
open Finset
variable {c : Bool} {F G : Chart c} {T R : Finset Pt} {v : V} {x : Pt}

theorem DeepPay.inside (a : DeepPay T F v) : F.f (1,1) ∈ T := by
  have m : F.f (1,1) ∈ star T v := by rw [a.2];simp
  exact (mem_filter.mp m).1

theorem DeepPay.next (a : DeepPay T F v) (u : x ∉ T) (n : x ≠ F.f (0,0))
    (b : EndPair T R F) (e : Adj (F.f (1,0)) x)
    (g : Adj (F.f (0,1)) x ∨ Adj (F.f (1,1)) x) : x=F.f (2,0) := by
  obtain ⟨i,rfl⟩ := F.back e
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (u a.inside).elim
  · exact (u b.second).elim
  · exact (n rfl).elim
  · exact (g.elim (fun m => F.no_adj (by decide +kernel) m) (fun m => F.no_adj (by decide +kernel) m)).elim
  · exact (g.elim (fun m => F.no_adj (by decide +kernel) m) (fun m => F.no_adj (by decide +kernel) m)).elim

theorem DeepPay.approach (a : DeepPay T F v) (b : DeepPay T G v)
    (n : G.f (0,0) ∉ T) (w : G.f (0,0) ≠ F.f (0,0))
    (z : EndPair T R F) :
    G.f (0,0)=F.f (2,0) ∨ G.f (0,0)=F.f (0,2) := by
  have s : DeepPay T F.swap v :=
    ⟨a.1,a.2.trans (insert_comm ..)⟩
  have m (y) (h : y ∈ star T v) : y=F.f (1,0) ∨ y=F.f (0,1) ∨ y=F.f (1,1) := by
    simpa only [a.2,mem_insert,mem_singleton] using h
  have l := m (G.f (1,0)) (by rw [b.2];simp)
  have r := m (G.f (0,1)) (by rw [b.2];simp)
  have e : G.f (1,0) ≠ G.f (0,1) := G.ne (by decide +kernel)
  have p : Adj (G.f (1,0)) (G.f (0,0)) := G.adj (by decide +kernel)
  have q : Adj (G.f (0,1)) (G.f (0,0)) := G.adj (by decide +kernel)
  have u : Adj (F.f (1,0)) (G.f (0,0)) →
      Adj (F.f (0,1)) (G.f (0,0)) ∨ Adj (F.f (1,1)) (G.f (0,0)) →
      G.f (0,0)=F.f (2,0) := a.next n w z
  have t : Adj (F.f (0,1)) (G.f (0,0)) →
      Adj (F.f (1,0)) (G.f (0,0)) ∨ Adj (F.f (1,1)) (G.f (0,0)) →
      G.f (0,0)=F.f (0,2) := s.next n w z.swap
  grind

namespace World.Dock
open scoped Classical
variable {D : World} {i j : D.Area} {t : D.Gate} {F G : Chart (D.hue t.val)}

theorem paid_once (A : D.Dock i t F) (B : D.Dock j t G) (h : D.Trim t)
    (d : (D.figures i).D=0) (g : (D.figures j).D=0)
    (k : 4 < (D.room t.val).card)
    (l : LeafPay (D.room t.val) D.rest F v ∨ DeepPay (D.room t.val) F v)
    (r : LeafPay (D.room t.val) D.rest G v ∨ DeepPay (D.room t.val) G v) : i=j := by
  have same (e : G.f (0,0)=F.f (0,0)) : i=j :=
    (regions D.rest).unique_cell A.pos (y:=j) (x:=i) (e ▸ B.pos)
  rcases l with a|a <;> rcases r with b|b
  · exact same (A.pair.leaf_unique h.slim B.pair a b)
  · exact (miss_ne_deep a.1 b.1).elim
  · exact (miss_ne_deep b.1 a.1).elim
  by_contra n
  rcases a.approach b (disjoint_left.mp (D.diff j t) B.pos) (mt same n) A.pair with p|p
  · have w : D.Dock j t F.wing := ⟨show F.f (2,0) ∈ j.val by rw [← p];exact B.pos,a.inside,A.left⟩
    exact (not_lt_of_ge (A.small_pair h d w g)) k
  · have w : D.Dock j t F.swap.wing := ⟨show F.f (0,2) ∈ j.val by rw [← p];exact B.pos,a.inside,A.right⟩
    exact (not_lt_of_ge (A.swap.small_pair h d w g)) k

theorem paid (A : D.Dock i t F) (h : D.Trim t) (d : (D.figures i).D=0) :
    ∃ G, D.Dock i t G ∧ ∃ v, LeafPay (D.room t.val) D.rest G v ∨ DeepPay (D.room t.val) G v := by
  by_cases u : F.f (1,1) ∈ D.room t.val
  · obtain ⟨v,m⟩ := A.pair.charge u
    exact ⟨F,A,v,.inr m⟩
  rcases A.leaf h d u with l|r
  · obtain ⟨v,m⟩ := A.pair.earn h.slim l
    exact ⟨F,A,v,.inl m⟩
  obtain ⟨v,m⟩ := A.swap.pair.earn h.slim r
  exact ⟨F.swap,A.swap,v,.inl m⟩

end World.Dock
end Hex.Honey

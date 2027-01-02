import CoveSeal
import PierPack

/-! Combine the two coverage steps, assembly requirements and four-cell mask in the order used by the resulting collision rows. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Shores
variable {a : ℕ} {C : List Seat} {I J' : Stock}

def BiEnd (D : List Pt) :=
    EndProof D 6 11 ∧ BinaryFlag 0 (basePair.toFinset ∪ D.toFinset)

theorem bi_checked {u : Rooms.Piece} (v : Limb basePair.toFinset D.toFinset true 6)
    (p : PrintAt D.toFinset u g) (f : (u.1.toFinset.image g.map).card=4)
    (e : Buds (basePair++D) D.toFinset 11 C) : BiEnd D :=
  ⟨certified_end v (from_print p) e,from_binary_print p f⟩

def BiLines (s : Seat) (L : List Panel) :=
  ∀ x ∈ L, BinaryFlag s.1 (cap s ∪ x.cells.toFinset)

structure BiList (s : Seat) (L : List Panel) : Prop where
  kit : Equipped s 6 11 L
  flags : BiLines s L

theorem BiList.nil (s : Seat) : BiList s [] := ⟨Equipped.nil _ _ _,by simp [BiLines]⟩

theorem BiList.add {i u v : ℕ} (p : BiEnd D) (h : BiList s L) :
    BiList s (⟨turned s D,i,u,v⟩::L) := by
  refine ⟨Equipped.add p.1 h.kit,?_⟩
  intro x b
  rcases List.mem_cons.mp b with rfl|b
  · exact p.2.turn s
  exact h.flags x b

structure Wide (D : List Pt) (s : Seat) (Z W : Stock) (L : List Panel) : Prop where
  join : TailList Z W
  screen : Accepts D s W L
  pack : Pack D s 6 49 11 L
  flags : BiLines s L

theorem Wide.add (p : Wide D s Z W L) (b : Wide D s I J' M) :
    Wide D s (Z++I) (W++J') (L++M) := by
  refine ⟨?_,?_,p.pack.add b.pack,fun x h => (List.mem_append.mp h).elim (p.flags x) (b.flags x)⟩
  · intro g i T j h
    rcases List.mem_append.mp j with j|j
    · exact List.mem_append_left _ (p.join _ i _ j h)
    exact List.mem_append_right _ (b.join _ i _ j h)
  intro X t y
  rcases List.mem_append.mp t with t|t
  · obtain ⟨x,i,e⟩ := p.screen _ t y
    exact ⟨_,List.mem_append_left _ i,e⟩
  obtain ⟨x,i,e⟩ := b.screen _ t y
  exact ⟨_,List.mem_append_right _ i,e⟩

end Grow.Saddle.Gauge

end Hex.Honey

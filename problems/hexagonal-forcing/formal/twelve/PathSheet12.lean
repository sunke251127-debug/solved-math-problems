import PathStamp12
import OuterShelf12

/-! Ordered pairs of unlike arms. The number of compatible leaves is counted by rows, and every class has at most one entry even across the two different kinds of branch. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}

variable {W F C G H : Finset Pt} {a e : Seat × Seat} {P : List Pose}
  {I J' : List (Seat × Seat)} {V₁ V₂ : Stock}


structure PathSheet (D : List Pt) (a : Seat × Seat) (L : List Panel) (P : List Pose) : Prop where
  core : PathCore D a
  short : Shelf D a.1 L
  mask : MarksOnly L
  moves : AllTurns D P
  check : PathTest P a

namespace PathSheet

theorem keys (w : PathSheet D a L P) (d : DeepBoard D a.2 5 44 M)
    (f : DeepBoard D a.2 5 44 N)
    (i : x ∈ L) (j : y ∈ M) (p : z ∈ L) (q : r ∈ N)
    (u : Allowed false x y=true) (v : Allowed false z r=true)
    (h : Congruent (D++x.cells++y.cells).toFinset (D++z.cells++r.cells).toFinset) :
    x.ix=z.ix ∧ line y=line r := by
  obtain ⟨e,g⟩ := PathBadge.fixed (w.core.draw w.short d i j (allowed u).2)
    (w.core.draw w.short f p q (allowed v).2) w.moves w.check h
  exact ⟨w.short.number i p e,line_common j q d f g⟩

theorem separated (w : PathSheet D a L P) (d : DeepBoard D a.2 5 44 M)
    (c : (M.map line).Nodup) : (layouts false D L M).Pairwise Distinct := by
  unfold layouts
  rw [List.pairwise_flatMap]
  constructor
  · intro x i
    rw [List.pairwise_map,List.pairwise_filter]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp c)
    intro y r j q ne u v h
    exact ne (w.keys d d i j i q u v h).2
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp w.short.positions)
  intro x z i p ne x₀ a₀ z₀ b₀
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp a₀
  obtain ⟨r,q,rfl⟩ := List.mem_map.mp b₀
  obtain ⟨s,u⟩ := List.mem_filter.mp j
  obtain ⟨t,v⟩ := List.mem_filter.mp q
  exact fun h => ne (w.keys d d i s p t u v h).1

theorem cross (w : PathSheet D a L P) (d : DoubleShelf D a.2 V₁ V₂ M N)
    (j : E ∈ layouts false D L M) (k : J ∈ layouts false D L N) : Distinct E J := by
  obtain ⟨x,i,y,q,_,u,rfl⟩ := in_layout.mp j
  obtain ⟨z,p,r,t,_,v,rfl⟩ := in_layout.mp k
  intro h
  exact d.unique.2.2 _ q _ t (w.keys d.six.board d.eight.board i q p t
    (by simp [Allowed,u]) (by simp [Allowed,v]) h).2

theorem tags (w : PathSheet D a L P) (d : DeepBoard D a.2 5 44 M)
    (i : E ∈ layouts false D L M) : PathTag E.toFinset D a := by
  obtain ⟨x,h,y,j,_,u,rfl⟩ := in_layout.mp i
  exact ⟨_,_,w.core.draw w.short d h j u⟩

theorem cover (w : PathSheet D a L P) (d : OuterShelf D a.2 V₁ M) :
    JoinsAt (layouts false D L M) D a.1 a.2 addW V₁ := by
  intro X i u Y j p f
  obtain ⟨x,h,z⟩ := w.short.screen _ i u
  obtain ⟨y,r,c⟩ := d.screen _ j p
  have b := tight_all w.mask d.masks _ h _ r (by rw [z,c]; exact f)
  refine ⟨_,in_layout.mpr ⟨_,h,_,r,.inl rfl,b,rfl⟩,?_⟩
  rw [List.toFinset_append,List.toFinset_append,z,c]
  exact Congruent.refl _

end PathSheet

end Saddle
end Grow
end Hex.Honey

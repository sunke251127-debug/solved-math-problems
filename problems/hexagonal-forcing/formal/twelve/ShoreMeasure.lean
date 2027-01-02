import ShoreGrid

/-! Under a nonidentity exchange, precisely the compatible diagonal pairs carry the corresponding symmetry. -/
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

variable {P : Finset Pt → Prop}

theorem exchange_ok (w : Exchange D s t L M g) (l : Keys L) (r : Keys M)
    (u : x ∈ L) (v : y ∈ M) (e : x.ix=y.ix) :
    (D++x.cells++y.cells).toFinset=(D++x.cells++y.cells).toFinset.image g.map := by
  obtain ⟨z,m,f,p⟩ := w.left x u
  obtain ⟨q,n,h,a⟩ := w.right y v
  have i := identify r.positions m v (f.symm.trans e)
  have j := identify l.positions n u (h.symm.trans e.symm)
  subst z q
  have c := same_iff.mp w.centre
  have t := same_iff.mp p
  have d := same_iff.mp a
  rw [map_list] at c t d
  rw [List.toFinset_append,List.toFinset_append,image_union,image_union,c,t,d,union_right_comm]



theorem Grid.fixed (w : Grid P d e D s t L M b h)
    (u : x ∈ L) (v : y ∈ M) (c : clearPair x y=true)
    (f : (D++x.cells++y.cells).toFinset=(D++x.cells++y.cells).toFinset.image g.map) :
    g.map=id ∨ (diagonal b x y=true ∧ g=h) := by
  have m := (w.draw _ u _ v c).2
  obtain ⟨a,k⟩ := allowed_turns m m f
  rcases w.motions.1 g a k with eq|⟨r,rfl⟩
  · exact .inl eq
  have eq := (cross m m f (w.motions.2 r) w.left w.right u v u v).1
  exact .inr ⟨by simp [diagonal,r,eq],rfl⟩

theorem Grid.satisfies (w : Grid P d e D s t L M b h)
    (u : x ∈ L) (v : y ∈ M) (c : clearPair x y=true)
    (R : Pose → Bool) (off : ∀ g : Pose, g.map=id → R g=false) :
    (∃ g : Pose, R g=true ∧
      (D++x.cells++y.cells).toFinset=(D++x.cells++y.cells).toFinset.image g.map) ↔
    diagonal b x y=true ∧ R h=true := by
  constructor
  · rintro ⟨g,a,f⟩
    rcases w.fixed u v c f with t|⟨r,rfl⟩
    · exact (Bool.false_ne_true ((off g t).symm.trans a)).elim
    exact ⟨r,a⟩
  rintro ⟨t,k⟩
  obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp t
  exact ⟨_,k,exchange_ok (w.motions.2 m) w.left w.right u v (eq_of_beq n)⟩

theorem Grid.measure (a : Grid P d e D s t L M b g) (z : Charted b L M n k) :
    Measured (layouts b D L M) (tally n k g) := by
  refine ⟨(rows_length _ _ _ _).trans z.rows,?_⟩
  intro f
  rw [f.of_tally,← z.fixed]
  apply number_chosen
  intro x i y j w
  apply Bool.eq_iff_iff.mpr
  rw [chosen,decide_eq_true_eq,Bool.and_eq_true]
  exact a.satisfies i j (allowed w).2 f.flag f.off

end Grow.Saddle.Gauge

end Hex.Honey

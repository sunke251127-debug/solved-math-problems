import ShoreCount

/-! Every nonidentity lattice symmetry of an order-ten optimum is supported by one of exactly three weighted trees. Counts over these three measured rosters therefore add without any dependence on the asymmetric cases. -/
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

open Books Census16 PointGroup

theorem symmetry_ten (a : Optimal A 10) : Test.nontrivial.holds A ↔ ¬Asymmetric A := by
  obtain ⟨M,m⟩ := a.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
  have z : 0<A.card := card_pos.mpr D.flat.non
  have b : Asymmetric A ↔ HasLabel A plain := by
    rw [← PointGroup.asymmetric_iff z]
    refine ⟨fun p => ?_,fun t => t.1.1⟩
    obtain ⟨⟨h,_⟩,r⟩ := bare_iff.mp p
    exact (plain_label a).mpr ⟨h,r⟩
  rw [b,plain_label a,Test.moved_iff]
  tauto

theorem motion_filter (f : Test) (i : f.holds A) : Test.nontrivial.holds A := by
  apply Test.moved_iff.mpr
  cases f
  · exact .inl (Test.half_iff.mp i)
  · exact .inr (Test.keep_iff.mp i).mirror
  · exact .inr (Test.swap_iff.mp i).mirror
  · exact .inr (Test.mirror_iff.mp i)
  exact Test.moved_iff.mp i

theorem where_ten (a : Optimal A 10) (i : Test.nontrivial.holds A) :
    (OfTree 4 A ∨ OfTree 6 A) ∨ OfTree 30 A := by
  obtain ⟨t,h,_⟩ := Books.partition.mp a
  by_cases l : t=sheet 4
  · exact .inl (.inl (l ▸ h : Exhibits A (sheet 4)))
  by_cases r : t=sheet 6
  · exact .inl (.inr (r ▸ h : Exhibits A (sheet 6)))
  by_cases q : t=sheet 30
  · exact .inr (q ▸ h : Exhibits A (sheet 30))
  exact ((not_or.mpr ((plain_label a).mp (necessarily_plain h l r q))) (Test.moved_iff.mp i)).elim

theorem disjoint_trees {i j : ℕ} (w : sheet i≠sheet j) (u : OfTree i A) (v : OfTree j A) : False :=
  w (unique_frame u v (Congruent.refl _))

theorem by_three {f : Test} {i j l : ℕ}
    (u : CountsClasses (fun A => OfTree 4 A ∧ f.holds A) i)
    (v : CountsClasses (fun A => OfTree 6 A ∧ f.holds A) j)
    (w : CountsClasses (fun A => OfTree 30 A ∧ f.holds A) l) :
    CountsClasses (fun A => Optimal A 10 ∧ f.holds A) (i+j+l) := by
  have a := unite u v (fun _ h t => disjoint_trees (by decide +kernel) h.1 t.1)
  have b := unite a w (by
    rintro A (p|p) r
    · exact disjoint_trees (by decide +kernel) p.1 r.1
    exact disjoint_trees (by decide +kernel) p.1 r.1)
  apply b.rewrite
  intro A
  constructor
  · rintro ((p|p)|p) <;> exact ⟨p.1.1,p.2⟩
  rintro ⟨h,q⟩
  rcases where_ten h (motion_filter f q) with (p|p)|p
  · exact .inl (.inl ⟨p,q⟩)
  · exact .inl (.inr ⟨p,q⟩)
  exact .inr ⟨p,q⟩

end Grow.Saddle.Gauge

end Hex.Honey

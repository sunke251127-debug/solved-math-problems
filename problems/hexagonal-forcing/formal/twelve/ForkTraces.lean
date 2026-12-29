import ForkObstacle
import TrinePanel

/-! Trace one or two designated six-cell rooms through arbitrary extensions at the opposite end. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

open Frontier
variable {h l m u : ℕ} {R : Matrix m} {o p : Pt}
variable {T : QuotientData h l m u} {L S U : List Pt} {i j : Fin m}
variable (c : TrineCopy T L R o D)
include c

theorem rigid_extension (hk : 1≤k) (a : Optimal D.A k) (y : 0<v)
    (mode : D.JunctionMode v n q) (d : Traced D S) (test : BorderTest S L o p) :
    Asymmetric D.A := by
  refine border_rigid hk a (shape_triple ⟨D,rfl,mode⟩ y) d test
    (fun u m => c.inside u (c.original m)) ?_
  intro z b h
  have w := c.left z b h
  rw [c.sites] at w
  exact List.mem_toFinset.mp w

theorem one_trace (hk : 3≤k) (a : Optimal D.A k) (one : (D.forks 3).card=1)
    (b : i≠T.block (B o)) (w : SixMark R T.block L i S) : Traced D S := by
  obtain ⟨t,m,_,z⟩ := c.keep_fork hk a b w
  intro x
  rw [← List.mem_toFinset,← z]
  constructor
  · exact fun l => ⟨_,m,l⟩
  rintro ⟨r,h,d⟩
  rwa [← card_le_one.mp one.le _ h _ m]

theorem two_traces (hk : 3≤k) (a : Optimal D.A k) (two : (D.forks 3).card=2)
    (b : i≠T.block (B o)) (w : SixMark R T.block L i S)
    (e : j≠T.block (B o)) (v : SixMark R T.block L j U) (sep : i≠j) :
    Traced D (S++U) := by
  obtain ⟨t,m,q,z⟩ := c.keep_fork hk a b w
  obtain ⟨r,n,s,g⟩ := c.keep_fork hk a e v
  have d : t≠r := by
    rintro rfl
    exact sep (c.faithful (q.symm.trans s))
  have f : D.forks 3={t,r} :=
    (eq_of_subset_of_card_le (insert_subset m (singleton_subset_iff.mpr n))
      (by rw [card_pair d,two])).symm
  intro x
  rw [List.mem_append,← List.mem_toFinset,← List.mem_toFinset,← z,← g,f]
  simp

end Ternary

end Hex.Honey

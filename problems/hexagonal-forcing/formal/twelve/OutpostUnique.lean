import OutpostGate

/-! At most one shared terminal at the center can be binary. Equivalently at least one of its four ports is private. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Seat
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
open Outpost
variable {s v : D.Gate}

theorem pair_away (hk : 3≤k) (a : Optimal D.A k)
    (e : D.forks 3={t,u}) (n : s≠t) (m : s≠u) (w : s ∈ D.joint r) :
    D.numRegion s=2 := by
  have y := (D.six_cells hk a.2.2.1 a.2.2.2 s).1
  have l := (D.at_joint.mp w).2
  have g : D.numRegion s≠3 := by
    intro eq
    have mem := (D.at_fork 3).mpr eq
    rw [e] at mem
    simp [n,m] at mem
  omega

theorem spare_unique (hk : 3≤k) (a : Optimal D.A k) (p : D.FourRoot r)
    (e : D.forks 3={t,u}) (n : t≠u)
    (f : s ∈ D.joint r) (g : v ∈ D.joint r)
    (i : s≠t) (j : s≠u) (x : v≠t) (y : v≠u) : s=v := by
  by_contra z
  have d := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at d
  have := p.pos
  have := p.size
  obtain ⟨B,b,_,F,w⟩ := D.matched_loose hk a p.size (by omega) (by decide) loose2 gridRun4
  have h := D.optimal_compact hk a r
  have choice (q) (c : q ∈ D.forks 3) : D.Chosen r q F B threes :=
    D.choose_ink h (D.at_joint.mp (D.root_near hk a p.pos c)).1 w
      (fun _ => D.triple_marks hk a p c)
  have cn : D.Chosen r s F B twins := D.choose_ink h (D.at_joint.mp f).1 w
    (fun _ => D.twin_marks hk a p (D.pair_away hk a e i j f))
  have cv : D.Chosen r v F B twins := D.choose_ink h (D.at_joint.mp g).1 w
    (fun _ => D.twin_marks hk a p (D.pair_away hk a e x y g))
  exact D.exclude_four (Outpost.blocked _ b) (choice t (by rw [e];simp))
    (choice u (by rw [e];simp)) cn cv n i.symm j.symm x.symm y.symm z

end World
end Hex.Honey

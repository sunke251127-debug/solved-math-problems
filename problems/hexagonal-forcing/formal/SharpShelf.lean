import PeakRule
import SingleSeat

/-! Apply the equal-side test to a clipped order, including roots
with many adjacent regions. Neither a connected complement nor a
single-region hypothesis is needed. -/
namespace Hex.Honey
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false

theorem Grow.peak_move {X Y : List Pt} {m n : ℕ} (a : PeakRule X m n)
    (g : Pose) (z : aligned X Y g=true) : PeakRule Y m n := by
  intro D i k h v u e
  exact a h v u ((aligned_congr z).trans e)

namespace World
variable (D : World) {k p : ℕ} {i : D.Area} {T S : Stock}
set_option maxHeartbeats 1200000

theorem clip_sides (hk : 3≤k) (a : Optimal D.A k)
    (n : (D.figures i).q=2*p) (m : D.target i=(p:ℤ)) (c : Bool) :
    (D.ports c i).card=p := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min a.2.2.1 a.2.2.2).2.1
  have h := D.separated (by omega) l
  obtain ⟨_,x,y⟩ := D.side_totals hk l z
  have r (b) := (D.target_bound h l x y (D.outer_region (by omega) l z i).2.2 b).1
  have := D.ports_count h i c
  have := r c
  have := r (!c)
  omega

theorem peak_cover (hk : 3≤k) (a : Optimal D.A k) (hp : 5≤p) (w : p≤6)
    (n : (D.figures i).q=2*p) (m : D.target i=(p:ℤ)) (d : (D.figures i).D=0)
    (lev : Level (3*p-5) S) (run : OnStock (Screen T p) S) :
    Within T (D.clip i) := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have g := D.optimal_compact hk a i
  have b : (D.sector i).core.card=3*p-5 := by
    have z := ((D.sector i).neutral g d).2.2
    change (D.sector i).qnum=2*p at n
    omega
  have v : Optimal (D.clip i) p := by
    apply D.clipped_optimal hk a (by omega) m
    have y := (D.sector i).bare_card g
    have e := D.region_list hk a.2.2.1 a.2.2.2 i
    have t : (D.figures i).y=0 ∧ (D.figures i).x=(D.figures i).q := by
      unfold Region.listed at e
      exact (e.resolve_left (fun h => by have := h.1;omega)).imp_right And.left
    have u : (D.figures i).z=3*p-5 := y.symm.trans b
    rw [(D.clip_card g).2,formula]
    rcases (show p=5 ∨ p=6 by omega) with rfl|rfl
    · rw [show sizeFormula 5=40 by decide]
      omega
    rw [show sizeFormula 6=49 by decide]
    omega
  obtain ⟨B,u,c,F,j⟩ := Grow.sector _ lev g d b
  obtain ⟨L,x,y,r,b',t,o⟩ := run B u
  have take {U} (place : (D.sector i).Assembly F U) (test : SplitAccept T p B U) :
      Within T (D.clip i) := by
    have e : Congruent (Seat.model B U).toFinset (D.clip i) :=
      ⟨_,F,(D.sector i).cells_of_model F g j place⟩
    have part : (Seat.part U).card=p := by
      rw [← D.port_model F (D.separated (by omega) l) place]
      exact D.clip_sides hk a n m c
    obtain ⟨X,y,b⟩ := test part (e.symm.convey v)
    exact ⟨_,y,b.trans e⟩
  exact ((D.sector i).arranged F g d j n r).2.elim (fun u => take u b')
    (fun b => b.elim (fun u => take u t) (fun u => take u o))

end World
end Hex.Honey

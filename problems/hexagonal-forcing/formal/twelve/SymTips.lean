import SymPorts
import TipMotion

/-! A free involution pairs both the tips and the tips adjacent to the root. At order sixteen just two signatures remain possible for a symmetric shape. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {n : ℕ}
theorem even_tips (m : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (x : ¬Asymmetric D.A) :
    2 ∣ (D.tipSet r).card ∧ 2 ∣ (D.firstTips r).card := by
  obtain ⟨p,h⟩ := D.wheel_of_motion a x
  have s := (D.one_root m a g).1
  have y : r.val=r.val.image p.g.chart.f := by
    have e := p.area r
    rwa [p.fixed_root m a g] at e
  have t (i : D.Area) (z : i ∈ D.tipSet r) : p.areaMap i ≠ i :=
    p.outside_root m a g h (D.in_sinkSet.mp (mem_filter.mp z).1).1
  exact ⟨paired_card p.area_action (fun i u => place_tip p.keep s y (p.area i) u) t,
    paired_card p.area_action (fun i u => place_first_tip p.keep s s y (p.area i) u)
      (fun i u => t i (mem_inter.mp u).1)⟩

theorem sym_rows16 (a : Optimal D.A 16) (g : D.gap r=1)
    (x : ¬Asymmetric D.A) :
    D.rootData r=(6,2,2,0) ∨ D.rootData r=(6,4,4,2) := by
  obtain ⟨u,w⟩ := D.even_tips (n:=3) (by decide) a g x
  obtain ⟨e,f⟩ := D.even_ports (n:=3) (by decide) a g x
  have q : (D.figures r).q=6 := by omega
  have k := D.in_rows16 a g
  simp [rootData,q,rows16,-Finset.card_eq_zero] at k
  simp [rootData,q,-Finset.card_eq_zero]
  omega

end Hex.Honey.World

import TenCoverage
import RootTables

/-! A ten-terminal optimal leaf need not maximize the number of
maximum independent sets. The two colour bounds still force five
terminals of each colour, so the full ten-terminal shelf applies. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem ten_clip (hk : 3≤k) (a : Optimal D.A k) (q : (D.figures i).q=10)
    (d : (D.figures i).D=0) (w : D.gap i=2) :
    D.target i=5 ∧ Within tenList (D.clip i) := by
  unfold gap at w
  have v : D.target i=5 := by omega
  refine ⟨v,?_⟩
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.separated (by omega) l
  have z := D.clean_min a.2.2.1 a.2.2.2
  obtain ⟨_,r,s⟩ := D.side_totals hk l z.2.1
  have y := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at y
  have g := D.optimal_compact hk a i
  have o : Optimal (D.clip i) 5 := by
    apply D.clipped_optimal hk a (by decide) (by omega)
    rw [(D.clip_card g).2,formula,show sizeFormula 5=40 by decide]
    omega
  have b : (D.sector i).core.card=10 := by
    have e : (D.sector i).core.card=(D.figures i).z := (D.sector i).bare_card g
    omega
  obtain ⟨B,u,c,F,j⟩ := Grow.sector _ level10 g d b
  obtain ⟨L,x,m,f,p,t,o'⟩ := seen10 B u
  have take {U} (place : (D.sector i).Assembly F U) (test : SplitAccept tenList 5 B U) :
      Within tenList (D.clip i) := by
    have e : Congruent (Seat.model B U).toFinset (D.clip i) :=
      ⟨_,F,(D.sector i).cells_of_model F g j place⟩
    have part : (Seat.part U).card=5 := by
      rw [← D.port_model F h place]
      have cap := D.target_bound (i:=i) h l r s (by omega)
      have := (cap c).1
      have := (cap (!c)).1
      have := D.ports_count h i c
      omega
    obtain ⟨X,y,w⟩ := test part (e.symm.convey o)
    exact ⟨_,y,w.trans e⟩
  exact ((D.sector i).arranged F g d j q f).2.elim (fun u => take u p)
    (fun b => b.elim (fun u => take u t) (fun u => take u o'))

end Hex.Honey.World

import EveryCore
import Catalogue
import HallBlock

/-! In an optimum with one region every start and every end must occur
on its rim. This rules out many cyclic phases before testing matchability. -/
namespace Hex.Honey
open Finset

namespace Grow

def SplitAccept (T : Stock) (k : ℕ) (B : List Pt) (U : List Seat) : Prop :=
  (Seat.part U).card=k → Accept T k B U

def Screen (T : Stock) (k : ℕ) (B : List Pt) : Prop :=
  ∃ L x y, Seat.check (2*k) B L x y=true ∧ SplitAccept T k B (Lanes.lane 0 0 L) ∧
    SplitAccept T k B (Lanes.lane 0 1 L) ∧ SplitAccept T k B (Lanes.lane 1 0 L)

theorem uneven {T k B U} (d : (Seat.part U).card ≠ k) : SplitAccept T k B U :=
  fun h => (d h).elim

end Grow

namespace World
open Grow
open scoped Classical
variable (D : World) {i : D.Area} {k : ℕ}

theorem lonely_ports (hk : 3 ≤ k) (l : Lower (OrderStates D.le) k)
    (z : D.A.card=H k+D.centres) (n : (D.figures i).q=2*k) (c : Bool) :
    (D.ports c i).card=k := by
  have t (b) : (D.ports b i).card ≤ k := by
    apply le_trans (card_le_card (D.port_sub b i))
    cases b
    · exact (D.side_totals hk l z).2.2.le
    exact (D.side_totals hk l z).2.1.le
  have := D.ports_count (D.separated (by omega) l) i c
  have := t c
  have := t (!c)
  omega

theorem lonely_degree (hk : 3 ≤ k) (e : forcing D.A=k) (g : D.A.card=H k)
    (r : Fintype.card D.Area=1) (i : D.Area) : (D.figures i).q=2*k := by
  have l : Lower (OrderStates D.le) k := e ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min e g).2.1
  have sub := Fintype.card_le_one_iff_subsingleton.mp r.le
  have y := D.total_ends
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ v => (v (sub.elim _ _)).elim)] at y
  have := (D.side_totals hk l z).1
  omega

theorem lonely_cover {T S : Stock} (hk : 3 ≤ k) (w : k ≤ 6) (a : Optimal D.A k)
    (n : (D.figures i).q=2*k) (lev : Level (3*k-5) S) (run : OnStock (Screen T k) S) :
    Within T D.A := by
  have e := a.2.2.1
  have v := a.2.2.2
  have l : Lower (OrderStates D.le) k := e ▸ D.firm (witness_iff D.A)
  have z := (D.clean_min e v).2.1
  have g := D.compact_area (by omega) l z i
  have q := (D.outer_region (by omega) l z i).2.1
  unfold Region.listed at q
  have d : (D.figures i).D=0 := by omega
  have f : H k=9*k-5 := by
    rw [formula]
    rcases (show k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega) with r|r|r|r <;> rw [r] <;> decide
  have b : (D.sector i).core.card=3*k-5 := by
    have y : (D.sector i).core.card=(D.figures i).z := (D.sector i).bare_card g
    omega
  obtain ⟨s,m⟩ := D.clip_card g
  have h : D.clip i=D.A := eq_of_subset_of_card_le s (by omega)
  obtain ⟨B,u,c,F,j⟩ := Grow.sector _ lev g d b
  obtain ⟨L,x,y,r,p,t,o⟩ := run B u
  have take {U} (place : (D.sector i).Assembly F U) (test : SplitAccept T k B U) :
      Within T D.A := by
    have v : Congruent (Seat.model B U).toFinset D.A :=
      ⟨_,F,h.symm.trans ((D.sector i).cells_of_model F g j place)⟩
    have part : (Seat.part U).card=k := by
      rw [← D.port_model F (D.separated (by omega) l) place]
      exact D.lonely_ports hk l z n c
    obtain ⟨X,y,b⟩ := test part (v.symm.convey a)
    exact ⟨_,y,b.trans v⟩
  exact ((D.sector i).arranged F g d j n r).2.elim (fun u => take u p)
    (fun b => b.elim (fun u => take u t) (fun u => take u o))

end World
end Hex.Honey

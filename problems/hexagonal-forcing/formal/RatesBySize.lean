import BigPacket
import Tiling

/-! Uniform marked data from the nineteen clipped shapes. The first
argument is the number of units of slack on a large region. -/
namespace Hex.Honey
open Finset Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
variable {k n r j d : ℕ}

namespace Charge
open Frontier

def plane : ℕ → Strip Poly
  | 0 => sixP
  | 1 => eightP
  | 2 => tenP
  | _ => dozenP

def edge : ℕ → Strip Poly
  | 0 => sixAtEnd
  | 1 => eightAtEnd
  | 2 => tenAtEnd
  | _ => dozenAtEnd

def endPacket (d : ℕ) (hub : Bool) :=
  if hub then hubEnd else blockEnd (edge d)

def innerPacket (d : ℕ) (hub : Bool) :=
  if hub then blockInside fourP else blockInside (plane d)

structure BigTests : Prop where
  ten : OnStock (fun A => RateTest A 5 tenAtEnd tenP) tenBank
  dozen : OnStock (fun A => RateTest A 6 dozenAtEnd dozenP) dozenBank

theorem Verified.read_table {B : List Pt} {m : ℕ} {R : Hex.Frontier.Matrix m} {L : List Tag}
    {P : List (Fin m × Bool)} {A C : List Bill} (v : Verified B R n L P)
    (r : regularBills L P A C)
    {D : World} {i : D.Area} (hk : 3≤k) (g : Optimal D.A k) (f : (n:ℤ)≤D.target i)
    (e : Congruent B.toFinset (D.clip i)) (d : D.DistinctHues i)
    {t u} (x : t ∈ D.joint i) (z : u ∈ D.joint i) :
    D.Bills i t u (if t=u then A else C) := by
  obtain ⟨_,F,h⟩ := e
  obtain ⟨B₀⟩ := v.key
  obtain ⟨K⟩ := D.region_key (D.optimal_compact hk g i) B₀ F h.symm
  exact v.use_bills K r x z (v.flag K hk g f x) (v.flag K hk g f z) d

end Charge
namespace World
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k n : ℕ}
variable {S T : Finset D.Area} {L M : List D.Area}


def SizeRates := ∀ i, ∀ t ∈ D.joint i, ∀ u ∈ D.joint i,
    D.Bills i t u (if t=u then endPacket (D.fee i) (D.isHub i)
      else innerPacket (D.fee i) (D.isHub i))

theorem size_rates (s : SingleSix) (v : BigTests) (hk : 7≤k) (a : Optimal D.A k)
    (b : ∀ i, D.PathSite i) : D.SizeRates := by
  have h : 3≤k := by omega
  intro i t x u y
  have d := (b i).flat
  have f := (b i).unique
  have z := (b i).kind
  have l := D.fee_cast h a i
  have p := l
  rw [gap,d] at l
  unfold endPacket innerPacket isHub
  by_cases g : i ∈ D.hubs
  · rw [if_pos g] at z
    have := (D.atHub.mp g).1
    have m := Menu2A.checked.read_table hub_rates h a (by omega) (D.four_cells h a g) f x y
    have r : hubMiddle=blockInside fourP := four_packets
    rw [r] at m
    simpa only [decide_eq_true g,if_true] using m
  rw [if_neg g] at z
  simp only [decide_eq_false g,Bool.false_eq_true,if_false]
  have := D.fee_rest h a i
  rcases (show D.fee i=0 ∨ D.fee i=1 ∨ D.fee i=2 ∨ D.fee i=3 by omega) with r|r|r|r
  · have q := (D.standard_away h a r).resolve_left fun w => g w.1
    have c := (D.six_cells_iff h a q).mp (by rw [z.2,r];rfl)
    have m := Menu3A.checked.read_table six_rates h a (by omega) c f x y
    rw [show sixEnd=blockEnd sixAtEnd from six_end,
      show Charge.sixMiddle=blockInside sixP from six_packets] at m
    rw [r]
    exact m
  · have c := (D.eight_iff h a (i:=i) (by omega) (by omega) d ⟨_,x⟩).mp
      (by rw [z.2,r];rfl)
    have m : D.Bills i t u (if t=u then eightEnd else eightMiddle) := by
      rcases c with c|c
      · exact Menu4A.checked.read_table eight_rates_A h a (by omega) c f x y
      exact Menu4C.checked.read_table eight_rates_C h a (by omega) c f x y
    rw [show eightEnd=blockEnd eightAtEnd from eight_end,
      show eightMiddle=blockInside eightP from eight_packets] at m
    rw [r]
    exact m
  · have w := (tile_sized s).mp (((D.by_tiles s hk a).mp b).2 i).2
    have c : (D.clip i).card=40 := by
      have o := D.region_list h a.2.2.1 a.2.2.2 i
      have m := (D.clip_card (D.optimal_compact h a i)).2
      unfold Region.listed at o
      omega
    have e : JointOptimal (D.clip i) 5 := by simpa [c] using w
    obtain ⟨B,p,q⟩ := complete5.2.2.covers.mpr e
    rw [r]
    exact v.ten B p h a (by omega) q f t x u y
  have w := (tile_sized s).mp (((D.by_tiles s hk a).mp b).2 i).2
  have c : (D.clip i).card=49 := by
    have o := D.region_list h a.2.2.1 a.2.2.2 i
    have m := (D.clip_card (D.optimal_compact h a i)).2
    unfold Region.listed at o
    omega
  have e : JointOptimal (D.clip i) 6 := by simpa [c] using w
  obtain ⟨B,p,q⟩ := (joint_six_of s).covers.mpr e
  rw [r]
  exact v.dozen B p h a (by omega) q f t x u y

end World
end Hex.Honey

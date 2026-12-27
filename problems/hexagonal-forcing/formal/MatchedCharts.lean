import MatchScreen
import LooseLeaf

/-! The two geometry searches used for lower bounds on inactive
rows. Both require a matching. Only the second requires D=0. -/
namespace Hex.Honey
open Finset
open scoped Classical
namespace Grow

def Matched (T : Stock) (B : List Pt) (U : List Seat) :=
  Hexagonal (Seat.model B U).toFinset → HasPerfect (Seat.model B U).toFinset →
  Within T (Seat.model B U).toFinset

def RimMatched (T : Stock) (q : ℕ) (B : List Pt) :=
  ∃ L x y, Seat.check q B L x y=true ∧ Matched T B (Lanes.lane 0 0 L) ∧
    Matched T B (Lanes.lane 0 1 L) ∧ Matched T B (Lanes.lane 1 0 L)

def LooseMatched (T : Stock) (q : ℕ) (B : List Pt) :=
  ∃ L U, Seat.covers B L=true ∧ Picks.generate Seat.clash L.length q L=U ∧
    ∀ V ∈ U, Matched T B V

variable {T S : Stock} {B : List Pt} {U : List Seat}

namespace Matched

theorem ok {i : ℕ} {L : List Pt} (e : T[i]?=some L)
    (g : Pose) (z : aligned L (Seat.model B U) g=true) : Matched T B U :=
  fun _ _ => ⟨L,List.mem_of_getElem? e,aligned_congr z⟩

theorem bad (v : Seat.evenTest (Seat.model B U)=false) : Matched T B U := by
  rintro h ⟨M,x⟩
  let D : World := ⟨(Seat.model B U).toFinset,M,flat_iff_holeFree.mpr h,x⟩
  have b : Balanced D.A := by
    refine colour_eq (E:=D.pairs) ?_ (fun _ m => D.single m)
    intro e a
    exact iff_of_true (edges_ends (D.edge_sub (D.inPairs.mp a))).1
      (edges_ends (D.edge_sub (D.inPairs.mp a))).2
  have := (Seat.even_iff _).mpr b
  simp [v] at this

theorem hall (X Y : List Pt)
    (v : hallTest (Seat.model B U) X Y=true) : Matched T B U :=
  fun _ a => (hall_bad v a).elim

theorem hole {D p} (z : lock (Seat.model B U) D p=true) : Matched T B U := by
  let L := Seat.model B U
  have a : p ∈ D ∧ p ∉ L := of_decide_eq_true (Bool.and_eq_true_iff.mp z).1
  intro h _
  obtain ⟨q,m,g⟩ := h.2.2 p (fun w => a.2 (List.mem_toFinset.mp w)) D.toFinset
  have trapped {v} (w : OutsideWalk L.toFinset p v) : v ∈ D := by
    induction w with
    | start _ => exact a.1
    | @step x y _ e n ih =>
      obtain ⟨i,rfl⟩ := e
      have b := List.all_eq_true.mp (Bool.and_eq_true_iff.mp z).2 _ ih
      have r := List.all_eq_true.mp b i (List.mem_finRange _)
      exact (of_decide_eq_true r).resolve_left (fun u => n (List.mem_toFinset.mpr u))
  exact (m (List.mem_toFinset.mpr (trapped g))).elim

end Matched
end Grow

namespace World
open Grow
variable (D : World) {k n q : ℕ} {i : D.Area} {T S : Stock}

theorem matched_model {B : List Pt} {U c} (F : Chart c) (g : (D.sector i).Compact)
    (e : (D.sector i).core=B.toFinset.image F.f) (m : (D.sector i).Assembly F U)
    (test : Matched T B U) : Within T (D.clip i) := by
  have z : Congruent (Seat.model B U).toFinset (D.clip i) :=
    ⟨_,F,(D.sector i).cells_of_model F g e m⟩
  have a : Hexagonal (D.clip i) := flat_iff_holeFree.mp ((D.sector i).truncated_flat g)
  have p := D.clip_perfect g
  have h : Hexagonal (Seat.model B U).toFinset ∧ HasPerfect (Seat.model B U).toFinset := by
    obtain ⟨_,G,y⟩ := z.symm
    rw [y]
    exact ⟨G.hex a,G.perfect p⟩
  obtain ⟨X,h,q⟩ := test h.1 h.2
  exact ⟨_,h,q.trans z⟩

theorem matched_rim (g : (D.sector i).Compact) (b : (D.sector i).core.card=n)
    (a : (D.figures i).q=q) (d : (D.figures i).D=0)
    (lev : Level n S) (run : OnStock (RimMatched T q) S) : Within T (D.clip i) := by
  obtain ⟨B,p,c,F,e⟩ := Grow.sector _ lev g d b
  obtain ⟨L,x,y,r,t,u,v⟩ := run B p
  exact ((D.sector i).arranged F g d e a r).2.elim (fun m => D.matched_model F g e m t)
    (fun h => h.elim (fun m => D.matched_model F g e m u) (fun m => D.matched_model F g e m v))

theorem matched_loose (hk : 3 ≤ k) (a : Optimal D.A k)
    (d : (D.figures i).q=q) (c : (D.figures i).z=n) (p : 0<n)
    (lev : LooseLevel n S) (run : OnStock (LooseMatched T q) S) : Within T (D.clip i) := by
  have h := D.optimal_compact hk a i
  have r := ((D.sector i).bare_card h).trans c
  have s := card_pos.mp (show 0 < (D.sector i).core.card by omega)
  obtain ⟨B,b,_,F,e⟩ := lev.list ((D.sector i).core_flat s).linked r
  obtain ⟨L,U,y,rfl,all⟩ := run B b
  obtain ⟨pick,inj,u,x,f,m⟩ := (D.sector i).placed_list F h s e d y
  obtain ⟨V,v,o⟩ := Picks.cover Seat.clash m f x le_rfl
  exact D.matched_model F h e ⟨pick,inj,u,o⟩ (all V v)

end World
end Hex.Honey

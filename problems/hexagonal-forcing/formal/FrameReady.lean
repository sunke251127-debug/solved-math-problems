import CorePorts
import ChartLimb

/-! Positive certification of sockets and transported wings. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
variable {h n m d k : ℕ} {S X L : List Pt} {b c : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {U V' : List (Row m)} {i j : Fin m}

variable {s t : Seat}

theorem apart_check {S X : List Pt}
    (a : ∀ p ∈ S, ∀ q ∈ X, ¬(p=q ∨ Adj p q)) : Apart S.toFinset X.toFinset :=
  fun p x q y => a p (List.mem_toFinset.mp x) q (List.mem_toFinset.mp y)

theorem Limb.turn (s : Seat) (h : Limb basePair.toFinset X.toFinset true k) :
    Limb (Seat.cap s).toFinset (turned s X).toFinset (tint s.2) k := by
  have u := s.pose.chart.limb_map h
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [e] at u
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

namespace QuotientData
variable (T : QuotientData h n m d)

structure CenterTable (L : List Pt) (R : Matrix m) (hop : Fin m → Fin m → Fin d) : Prop where
  layout : T.toLayout.lists L
  flat : Flat L.toFinset
  good : T.Good
  law : R.legal
  paths : T.links.accounts R hop

theorem center_table (R : Matrix m) (hop : Fin m → Fin m → Fin d)
    (pos : 0<h) (ls : T.toLayout.lists L) (q : T.Correct)
    (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop) :
    T.CenterTable L R hop := by
  have e := T.toLayout.exact_cells ls
  obtain ⟨A,_,g,t⟩ := (T.toLayout.shell pos q).flat
  have u : A=L.toFinset := by ext v;exact Iff.of_eq (congrFun (g.symm.trans e) v)
  exact ⟨ls,u ▸ t,a,law,arcs⟩

theorem CenterTable.center {T : QuotientData h n m d} (z : T.CenterTable L R hop)
    (p : T.Socket (Seat.cap s).toFinset i) (q : T.Socket (Seat.cap t).toFinset j)
    (a : simple R i (!tint s.2)) (d : simple R j (!tint t.2))
    (e : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap t, ¬(x=y ∨ Adj x y))
    (U : List (Row m)) (v : Floor R (fullMask m) (neither i j) k U=true)
    (ls : ∀ p ∈ Seat.cap s, p ∈ L) (rs : ∀ p ∈ Seat.cap t, p ∈ L) :
    Central L.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) k := by
  refine ⟨z.flat,p.flat,q.flat,
    fun _ w => List.mem_toFinset.mpr (ls _ (List.mem_toFinset.mp w)),
    fun _ w => List.mem_toFinset.mpr (rs _ (List.mem_toFinset.mp w)),apart_check e,
    _,T.toLayout.exact_cells z.layout,T.toMesh.physical z.good.valid,
    T.socket_held z.good p,T.socket_held z.good q,?_,?_,
    T.fixed_two z.good z.law z.paths p q v⟩
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths p a
  simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths q d

end QuotientData
end Hex.Honey

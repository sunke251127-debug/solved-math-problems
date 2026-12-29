import ForkRates
import ForkAnchor

/-! Translate a finite floor table into the three-socket central certificate. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt}

namespace QuotientData
variable {h n m d : ℕ} {R : Matrix m} {hop : Fin m → Fin m → Fin d}
    {L : List Pt} {i j k : Fin m} {T : QuotientData h n m d}
    {s t u : Seat}

theorem CenterTable.fork_cost (z : T.CenterTable L R hop)
    (p : T.Socket (Seat.cap s).toFinset i) (q : T.Socket (Seat.cap t).toFinset j)
    (r : T.Socket (Seat.cap u).toFinset k)
    (a : simple R i (!tint s.2)) (b : simple R j (!tint t.2)) (c : simple R k (!tint u.2))
    (f : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap t, ¬(x=y ∨ Adj x y))
    (g : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap u, ¬(x=y ∨ Adj x y))
    (w : ∀ x ∈ Seat.cap t, ∀ y ∈ Seat.cap u, ¬(x=y ∨ Adj x y))
    (U V' : List (Row m))
    (v : Floor R (fullMask m) (blockedThree i j k) 1 U=true)
    (l : Floor R (absent i) (blockedThree i j k) 2 V'=true)
    (ls : ∀ p ∈ Seat.cap s, p ∈ L) (rs : ∀ p ∈ Seat.cap t, p ∈ L)
    (ts : ∀ p ∈ Seat.cap u, p ∈ L) :
    ForkPriceCore L.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset
      (Seat.cap u).toFinset (tint s.2) (tint t.2) (tint u.2) := by
  refine ⟨z.flat,p.flat,q.flat,r.flat,
    fun _ w => List.mem_toFinset.mpr (ls _ (List.mem_toFinset.mp w)),
    fun _ w => List.mem_toFinset.mpr (rs _ (List.mem_toFinset.mp w)),
    fun _ w => List.mem_toFinset.mpr (ts _ (List.mem_toFinset.mp w)),
    apart_check f,apart_check g,apart_check w,_,T.toLayout.exact_cells z.layout,
    T.toMesh.physical z.good.valid,T.socket_held z.good p,T.socket_held z.good q,
    T.socket_held z.good r,?_,?_,?_,?_⟩
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths p a
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths q b
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths r c
  simpa only [Bool.not_not] using T.fork_credit z.good z.law z.paths p q r a v l

end QuotientData

end Hex.Honey

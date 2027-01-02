import ForkRates
import TrioFloor
import TurnCredit

/-! A short branch of credit k adds k+2 together with the central clip. The toll cancels separately in every state. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000


open Grow
variable {A S T U W X Y : Finset Pt} {b c d : Bool} {k : ℕ}

theorem ForkPriceCore.add_credit (a : ForkPriceCore A S T U b c d)
    (x : BranchCredit S W b k) (h : Apart (A \ S) W) :
    Central (A ∪ W) T U c d (2+k) := by
  obtain ⟨P,p,m,h₁,h₂,h₃,s₁,s₂,s₃,f⟩ := a.witness
  obtain ⟨Q,q,n,l,r⟩ := x.witness
  have t := CommonDisk.meet a.long a.sub h
  have g := t.overlap_at p q m n h₁ l
  have e : A ∪ (S ∪ W)=A ∪ W := by rw [← union_assoc,union_eq_left.mpr a.sub]
  have flat := t.join a.flat x.flat
  have o := overlay_cells (U:=verts S) p q
  rw [e] at o flat
  have L : ∀ i ∈ verts T, Live P.C i := by
    intro i j
    rw [p,← live_repr]
    exact verts_mono a.west j
  have R : ∀ i ∈ verts U, Live P.C i := by
    intro i j
    rw [p,← live_repr]
    exact verts_mono a.east j
  have y := g.hold_next h₂ L a.sw.vertices
  have z := g.hold_next h₃ R a.se.vertices
  refine ⟨flat,a.left,a.right,a.west.trans subset_union_left,a.east.trans subset_union_left,
    a.we,_,o,g.perfect,y,z,g.permit_next s₂ L a.sw.vertices,
    g.permit_next s₃ R a.se.vertices,?_⟩
  intro v j₀
  obtain ⟨left,right⟩ := g.legal.mp j₀
  have step := g.add_at j₀ s₁ (f v left) (r v right)
    (fun i j => (mem_union.mp j).elim (L i) (R i))
    (disjoint_union_right.mpr ⟨a.sw.vertices,a.se.vertices⟩)
  exact fun J j => step J (by omega)

theorem ForkPriceCore.join_ten (a : ForkPriceCore A S T U b c d)
    (x : BranchCredit S W b 2) (y : Limb T X c 3) (z : Limb U Y d 3)
    (h : Apart (A \ S) W) (i : Apart (A \ T) X) (j : Apart (A \ U) Y)
    (l : Apart W X) (r : Apart W Y) (q : Apart X Y) (m : A.card+W.card+X.card+Y.card=H 10) :
    Optimal (A ∪ W ∪ X ∪ Y) 10 := by
  apply (a.add_credit x h).fork y z (left_more i l) (left_more j r) q (by decide)
  rwa [card_union_of_disjoint (disjoint_patch x.clear h)]

namespace QuotientData
open Frontier Grow
variable {h n m d : ℕ} {L : List Pt} {s t u : Seat} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m}

theorem CenterTable.priced (z : T.CenterTable L R hop)
    (p : T.Socket (Seat.cap s).toFinset i) (q : T.Socket (Seat.cap t).toFinset j)
    (w : T.Socket (Seat.cap u).toFinset r)
    (a : simple R i (!tint s.2)) (b : simple R j (!tint t.2)) (c : simple R r (!tint u.2))
    (e : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap t, ¬(x=y ∨ Adj x y))
    (f : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap u, ¬(x=y ∨ Adj x y))
    (g : ∀ x ∈ Seat.cap t, ∀ y ∈ Seat.cap u, ¬(x=y ∨ Adj x y))
    (U : List (Row m)) (v : Floor R (fullMask m) (blockedThree i j r) 1 U=true)
    (W : List (Row m)) (d₀ : Floor R (absent i) (blockedThree i j r) 2 W=true)
    (ls : ∀ p ∈ Seat.cap s, p ∈ L) (ms : ∀ p ∈ Seat.cap t, p ∈ L)
    (rs : ∀ p ∈ Seat.cap u, p ∈ L) :
    ForkPriceCore L.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (Seat.cap u).toFinset
      (tint s.2) (tint t.2) (tint u.2) := by
  refine ⟨z.flat,p.flat,q.flat,w.flat,
    fun _ h => List.mem_toFinset.mpr (ls _ (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr (ms _ (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr (rs _ (List.mem_toFinset.mp h)),
    apart_check e,apart_check f,apart_check g,
    _,T.toLayout.exact_cells z.layout,T.toMesh.physical z.good.valid,
    T.socket_held z.good p,T.socket_held z.good q,T.socket_held z.good w,?_,?_,?_,
    ?_⟩
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths p a
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths q b
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths w c
  simpa only [Bool.not_not] using T.fork_credit z.good z.law z.paths p q w a v d₀

end QuotientData

end Hex.Honey

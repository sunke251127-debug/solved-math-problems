import TrioBase

/-! A single conditional pin certificate for a centre with three exposed ends. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QuotientData
open Frontier Grow
variable {h n m d k : ℕ} {L : List Pt} {s t u : Seat} {T : QuotientData h n m d}
  {R : Matrix m} {hop : Fin m → Fin m → Fin d} {i j r : Fin m} {W : List (Row m)}

def exceptThree (i j r : Fin m) := omitMask (neither i j) (2^r.val)

theorem keep_three (i j r : Fin m) :
    i ∉ decode m (exceptThree i j r) ∧ j ∉ decode m (exceptThree i j r) ∧
    r ∉ decode m (exceptThree i j r) := by
  simp [exceptThree,neither,absent,omit_bits]

theorem fixed_three {S X Y : Finset Pt} (a : T.Good) (law : R.legal)
    (arcs : T.links.accounts R hop)
    (s : T.Socket S i) (x : T.Socket X j) (y : T.Socket Y r)
    (v : Floor R (fullMask m) (exceptThree i j r) k W=true) :
    FixedCost T.patch (verts S ∪ (verts X ∪ verts Y)) k := by
  intro f h P t
  obtain ⟨g,z,l⟩ := T.read a f h
  have w := (T.links.same_states R hop arcs g).mp z
  have e : (P.image T.block).card < k := card_image_le.trans_lt t
  obtain ⟨b,p,q,o,u⟩ := Frontier.alternative law v w (by simp) e
  refine ⟨_,T.write a ((T.links.same_states R hop arcs b).mpr p),
    fun v d m => (q _ (mem_image_of_mem _ d)).trans (l v m).symm,?_,?_⟩
  · obtain ⟨g,gap⟩ := Function.ne_iff.mp u
    obtain ⟨c,y⟩ := T.rep a g
    exact ⟨_,c,by rw [Function.comp_apply,l _ c,y];exact gap⟩
  intro v h
  rcases mem_union.mp h with h|h
  · rw [Function.comp_apply,l _ (s.sub _ h),(s.mark _ (s.sub _ h)).mp h,o _ (keep_three i j r).1]
  rcases mem_union.mp h with h|h
  · rw [Function.comp_apply,l _ (x.sub _ h),(x.mark _ (x.sub _ h)).mp h,o _ (keep_three i j r).2.1]
  rw [Function.comp_apply,l _ (y.sub _ h),(y.mark _ (y.sub _ h)).mp h,o _ (keep_three i j r).2.2]

theorem CenterTable.centred (z : T.CenterTable L R hop)
    (p : T.Socket (Seat.cap s).toFinset i) (q : T.Socket (Seat.cap t).toFinset j)
    (w : T.Socket (Seat.cap u).toFinset r)
    (a : simple R i (!tint s.2)) (b : simple R j (!tint t.2)) (c : simple R r (!tint u.2))
    (e : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap t, ¬(x=y ∨ Adj x y))
    (f : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap u, ¬(x=y ∨ Adj x y))
    (g : ∀ x ∈ Seat.cap t, ∀ y ∈ Seat.cap u, ¬(x=y ∨ Adj x y))
    (U : List (Row m)) (v : Floor R (fullMask m) (exceptThree i j r) k U=true)
    (ls : ∀ p ∈ Seat.cap s, p ∈ L) (ms : ∀ p ∈ Seat.cap t, p ∈ L)
    (rs : ∀ p ∈ Seat.cap u, p ∈ L) :
    ThreeSite L.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (Seat.cap u).toFinset
      (tint s.2) (tint t.2) (tint u.2) k := by
  refine ⟨z.flat,p.flat,q.flat,w.flat,
    fun _ h => List.mem_toFinset.mpr (ls _ (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr (ms _ (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr (rs _ (List.mem_toFinset.mp h)),
    apart_check e,apart_check f,apart_check g,
    _,T.toLayout.exact_cells z.layout,T.toMesh.physical z.good.valid,
    T.socket_held z.good p,T.socket_held z.good q,T.socket_held z.good w,?_,?_,?_,
    fixed_three z.good z.law z.paths p q w v⟩
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths p a
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths q b
  simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths w c

end QuotientData
end Hex.Honey

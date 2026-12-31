import Charged
import FrameReady

/-! The two interfaces may turn on independently. Each nonsilent
one can lower the central cost by one. The four floor hypotheses
cover both possible colours and every local state. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
variable {h n m d k : ℕ} {S X L : List Pt} {b c : Bool}
variable {R : Matrix m} {hop : Fin m → Fin m → Fin d}
variable {U V' Y Z : List (Row m)} {i j : Fin m}

namespace QuotientData
variable (T : QuotientData h n m d)

theorem credit_four {S X : Finset Pt} (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (s : T.Socket S i) (x : T.Socket X j)
    (d : simple R i b) (e : simple R j c)
    (v : Floor R (fullMask m) (neither i j) (k-2) U=true)
    (l₀ : Floor R (absent i) (neither i j) (k-1) Y=true)
    (r₀ : Floor R (absent j) (neither i j) (k-1) Z=true)
    (p : Floor R (neither i j) (neither i j) k V'=true) :
    ∀ f, Legal T.patch f → HeldAt T.patch (verts S ∪ verts X)
      (k-toll (verts S) (!b) f-toll (verts X) (!c) f) f := by
  intro f h P t
  obtain ⟨g,z,l⟩ := T.read a f h
  have w := (T.links.same_states R hop arcs g).mp z
  have y := card_image_le (f:=T.block) (s:=P)
  have alt : ∃ r, OrderStates R.rel r ∧ (∀ u ∈ P.image T.block, r u=g u) ∧
      (∀ u ∉ decode m (neither i j), r u=g u) ∧ r ≠ g := by
    have left (z₁ : toll (verts S) (!b) f=0) : g i=(!b) := by
      let q := T.representative i
      obtain ⟨z,j⟩ := T.rep a i
      have z₂ : ∀ v ∈ verts S, f v=(!b) := by
        unfold toll at z₁
        split at z₁
        · assumption
        omega
      rw [← j,← l q z,z₂ _ ((s.mark _ z).mpr j)]
    have right (z₁ : toll (verts X) (!c) f=0) : g j=(!c) := by
      let q := T.representative j
      obtain ⟨z,i⟩ := T.rep a j
      have z₂ : ∀ v ∈ verts X, f v=(!c) := by
        unfold toll at z₁
        split at z₁
        · assumption
        omega
      rw [← i,← l q z,z₂ _ ((x.mark _ z).mpr i)]
    by_cases h₀ : toll (verts S) (!b) f=0
    · have qi := left h₀
      by_cases h₁ : toll (verts X) (!c) f=0
      · have qj := right h₁
        refine Frontier.alternative law p w ?_ (by omega)
        intro r h
        have disj : r=i ∨ r=j := by
          by_contra u
          exact h (by simp [neither,absent,omit_bits,(not_or.mp u).1,(not_or.mp u).2])
        rcases disj with rfl|rfl
        · rw [qi]
          exact quiet law d
        rw [qj]
        exact quiet law e
      refine Frontier.alternative law l₀ w ?_ (by omega)
      intro r h
      obtain rfl : r=i := by simpa [absent,omit_bits] using h
      rw [qi]
      exact quiet law d
    by_cases h₁ : toll (verts X) (!c) f=0
    · have qj := right h₁
      refine Frontier.alternative law r₀ w ?_ (by omega)
      intro r h
      obtain rfl : r=j := by simpa [absent,omit_bits] using h
      rw [qj]
      exact quiet law e
    exact Frontier.alternative law v w (by simp) (by omega)
  obtain ⟨r,p,q,o,u⟩ := alt
  refine ⟨_,T.write a ((T.links.same_states R hop arcs r).mpr p),
    fun v d m => (q _ (mem_image_of_mem _ d)).trans (l v m).symm,?_,?_⟩
  · obtain ⟨g,gap⟩ := Function.ne_iff.mp u
    obtain ⟨c,y⟩ := T.rep a g
    exact ⟨_,c,by rw [Function.comp_apply,l _ c,y];exact gap⟩
  intro v h
  rcases mem_union.mp h with h|h
  · rw [Function.comp_apply,l _ (s.sub _ h),(s.mark _ (s.sub _ h)).mp h,o _ (other_fixed i j).1]
  rw [Function.comp_apply,l _ (x.sub _ h),(x.mark _ (x.sub _ h)).mp h,o _ (other_fixed i j).2]

variable {s t : Seat}

theorem CenterTable.four {T : QuotientData h n m d} (z : T.CenterTable L R hop)
    (p : T.Socket (Seat.cap s).toFinset i) (q : T.Socket (Seat.cap t).toFinset j)
    (a : simple R i (!tint s.2)) (d : simple R j (!tint t.2))
    (e : ∀ x ∈ Seat.cap s, ∀ y ∈ Seat.cap t, ¬(x=y ∨ Adj x y))
    (U V' : List (Row m)) (v : Floor R (fullMask m) (neither i j) (k-2) U=true)
    (l₀ : Floor R (absent i) (neither i j) (k-1) Y=true)
    (r₀ : Floor R (absent j) (neither i j) (k-1) Z=true)
    (w : Floor R (neither i j) (neither i j) k V'=true)
    (ls : ∀ p ∈ Seat.cap s, p ∈ L) (rs : ∀ p ∈ Seat.cap t, p ∈ L) :
    Credit L.toFinset (Seat.cap s).toFinset (Seat.cap t).toFinset (tint s.2) (tint t.2) k := by
  refine ⟨z.flat,p.flat,q.flat,
    fun _ w => List.mem_toFinset.mpr (ls _ (List.mem_toFinset.mp w)),
    fun _ w => List.mem_toFinset.mpr (rs _ (List.mem_toFinset.mp w)),apart_check e,
    _,T.toLayout.exact_cells z.layout,T.toMesh.physical z.good.valid,
    T.socket_held z.good p,T.socket_held z.good q,?_,?_,
    ?_⟩
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths p a
  · simpa only [Bool.not_not] using T.socket_allows z.good z.law z.paths q d
  simpa only [Bool.not_not] using T.credit_four z.good z.law z.paths p q a d v l₀ r₀ w

end QuotientData
end Hex.Honey

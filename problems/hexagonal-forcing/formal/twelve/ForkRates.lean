import ForkPriceCore

/-! Two local state calculations suffice. When the long port is inactive the central cost is two, otherwise it is at least one. -/
namespace Hex.Honey
open Finset Frontier Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g : Pose}

namespace QuotientData
variable {h n m d : ℕ} {R : Matrix m} {hop : Fin m → Fin m → Fin d}
    {L J : List (Row m)} {i j k : Fin m}
variable (T : QuotientData h n m d) {S X Y : Finset Pt} {b : Bool}

def blockedThree (i j k : Fin m) := omitMask (neither i j) (2^k.val)

theorem fork_credit (a : T.Good) (law : R.legal) (arcs : T.links.accounts R hop)
    (s : T.Socket S i) (x : T.Socket X j) (y : T.Socket Y k)
    (d₀ : simple R i b)
    (v : Floor R (fullMask m) (blockedThree i j k) 1 L=true)
    (p : Floor R (absent i) (blockedThree i j k) 2 J=true) :
    ∀ f, Legal T.patch f → HeldAt T.patch (verts S ∪ (verts X ∪ verts Y))
      (2-toll (verts S) (!b) f) f := by
  intro f h P t
  obtain ⟨g,z,l⟩ := T.read a f h
  have w := (T.links.same_states R hop arcs g).mp z
  have y₁ := card_image_le (f:=T.block) (s:=P)
  have alt : ∃ r, OrderStates R.rel r ∧ (∀ u ∈ P.image T.block, r u=g u) ∧
      (∀ u ∉ decode m (blockedThree i j k), r u=g u) ∧ r ≠ g := by
    by_cases h₀ : toll (verts S) (!b) f=0
    · have qi : g i=(!b) := by
        let q := T.representative i
        obtain ⟨z,j⟩ := T.rep a i
        have z₂ : ∀ v ∈ verts S, f v=(!b) := by
          unfold toll at h₀
          split at h₀
          · assumption
          omega
        rw [← j,← l q z,z₂ _ ((s.mark _ z).mpr j)]
      refine Frontier.alternative law p w ?_ (by omega)
      intro r h
      obtain rfl : r=i := by simpa [absent,omit_bits] using h
      rw [qi]
      exact quiet law d₀
    exact Frontier.alternative law v w (by simp) (by omega)
  obtain ⟨r,p,q,o,u⟩ := alt
  refine ⟨_,T.write a ((T.links.same_states R hop arcs r).mpr p),
    fun v d m => (q _ (mem_image_of_mem _ d)).trans (l v m).symm,?_,?_⟩
  · obtain ⟨g,gap⟩ := Function.ne_iff.mp u
    obtain ⟨c,y⟩ := T.rep a g
    exact ⟨_,c,by rw [Function.comp_apply,l _ c,y];exact gap⟩
  intro v h
  rcases mem_union.mp h with h|h
  · rw [Function.comp_apply,l _ (s.sub _ h),(s.mark _ (s.sub _ h)).mp h,o _ (by
      simp [blockedThree,neither,absent,omit_bits])]
  rcases mem_union.mp h with h|h
  · rw [Function.comp_apply,l _ (x.sub _ h),(x.mark _ (x.sub _ h)).mp h,o _ (by
      simp [blockedThree,neither,absent,omit_bits])]
  rw [Function.comp_apply,l _ (y.sub _ h),(y.mark _ (y.sub _ h)).mp h,o _ (by
    simp [blockedThree,neither,absent,omit_bits])]

end QuotientData

end Hex.Honey

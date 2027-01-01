import WeakGuard

/-! Removing an exposed coordinate can create at most one new essential coordinate. A whole list of deletions needs just one floor certificate. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open Frontier
variable {m a z k : ℕ} {R : Matrix m} {rows : List (Row m)}

structure Plug where
  area : Finset Pt
  bit : Bool

structure Gate (m : ℕ) where
  plug : Plug
  mark : Fin m
  pivot : Fin m

variable {x : Gate m} {L : List (Gate m)} {f : Fin m → Bool}

structure Gate.Ready (R : Matrix m) (a : ℕ) (x : Gate m) : Prop where
  quiet : simple R x.mark (!x.plug.bit)
  kept : x.pivot ∈ decode m a
  reaches : Frontier.dir R.rel x.mark (!x.plug.bit) x.pivot
  covers : ∀ v, v ≠ x.mark → Frontier.dir R.rel x.mark (!x.plug.bit) v →
    Frontier.dir R.rel x.pivot (!x.plug.bit) v

def losses (L : List (Gate m)) (f : Fin m → Bool) :=
  L.filter fun x => f x.mark != x.plug.bit

theorem Gate.stop (h : R.legal) (r : x.Ready R a) (l : OrderStates R.rel f)
    {v} (ne : v ≠ x.mark) (e : Frontier.dir R.rel x.mark (f x.mark) v) :
    f x.mark ≠ x.plug.bit ∧ Frontier.dir R.rel x.pivot (f x.pivot) v := by
  have d : f x.mark ≠ x.plug.bit := by
    intro w
    apply ne
    apply Frontier.quiet h r.quiet
    rwa [Bool.not_not,← w]
  have q : f x.mark = (!x.plug.bit) := by
    cases u : f x.mark <;> cases t : x.plug.bit <;> first | rfl | exact (d (u.trans t.symm)).elim
  rw [q] at e
  have s := r.reaches
  have p : f x.pivot = (!x.plug.bit) := by
    cases t : (!x.plug.bit) <;> rw [t] at q s
    · change R.rel x.pivot x.mark at s
      cases j : f x.pivot
      · rfl
      exact (Bool.false_ne_true (q.symm.trans (l _ _ s j))).elim
    exact l _ _ s q
  rw [p]
  exact ⟨d,r.covers _ ne e⟩

theorem after_deletion (h : R.legal) (w : Floor R a z k rows=true)
    (ready : ∀ x ∈ L, x.Ready R a) (complete : ∀ i ∉ decode m a, ∃ x ∈ L, x.mark=i)
    (l : OrderStates R.rel f) :
    k ≤ (pins R.rel f ∩ decode m z).card + (losses L f).length := by
  let D := univ.filter fun u => f u=true
  have bits_f : bits D=f := funext fun u => Bool.eq_iff_iff.mpr (by simp [D])
  let I := D ∩ decode m a
  have c : Closed R.rel (decode m a) I := by
    refine ⟨inter_subset_right,?_⟩
    intro u hu v hv e
    have t := (mem_filter.mp (mem_inter.mp hu).1).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l _ _ e t⟩,hv⟩
  have same (u) (t : u ∈ decode m a) : bits I u=f u := by
    rw [← bits_f]
    exact Bool.eq_iff_iff.mpr (by simp [I,t])
  let B := ((losses L f).map Gate.pivot).toFinset
  have size : B.card ≤ (losses L f).length := by
    unfold B
    apply le_trans (List.toFinset_card_le _)
    rw [List.length_map]
  have sub : openPins R.rel (decode m a) (decode m z) I ⊆ (pins R.rel f ∩ decode m z) ∪ B := by
    intro v g
    obtain ⟨e,y⟩ := mem_filter.mp g
    apply mem_union.mpr
    by_cases b : v ∈ B
    · exact .inr b
    left
    refine mem_inter.mpr ⟨?_,e⟩
    rw [mem_pins,← bits_f,← no_stop (closed_top.mpr (bits_f.symm ▸ l))]
    rintro ⟨u,_,d,p⟩
    rw [bits_f] at p
    by_cases t : u ∈ decode m a
    · exact y ⟨u,t,d,by rw [same u t];exact p⟩
    obtain ⟨x,o,rfl⟩ := complete u t
    obtain ⟨j,r⟩ := Gate.stop h (ready _ o) l d p
    have q : x.pivot ∈ B := List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨o,bne_iff_ne.mpr j⟩,rfl⟩)
    have a' := (ready _ o).kept
    exact y ⟨_,a',fun w => b (w.symm ▸ q),by rw [same _ a'];exact r⟩
  exact (floor_lower h w c).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left size _)))

theorem keep_gates (h : R.legal) (w : Floor R a z k rows=true)
    (ready : ∀ x ∈ L, x.Ready R a) (complete : ∀ i ∉ decode m a, ∃ x ∈ L, x.mark=i)
    (l : OrderStates R.rel f) {S : Finset (Fin m)}
    (sz : S.card < k - (losses L f).length) :
    ∃ g, OrderStates R.rel g ∧ (∀ u ∈ S, g u=f u) ∧
      (∀ u ∉ decode m z, g u=f u) ∧ g ≠ f := by
  let U := S ∪ (univ \ decode m z)
  have y : ¬ Identifies (OrderStates R.rel) f U := by
    intro force
    have small : pins R.rel f ∩ decode m z ⊆ S := by
      intro u g
      obtain ⟨p,q⟩ := mem_inter.mp g
      exact (mem_union.mp (((R.law h).pin_iff l U).mp force p)).resolve_right
        (fun d => (mem_sdiff.mp d).2 q)
    have := after_deletion h w ready complete l
    have := card_le_card small
    omega
  unfold Identifies at y
  push Not at y
  obtain ⟨g,t,s,n⟩ := y
  refine ⟨g,t,fun u e => ?_,fun u e => ?_,?_⟩
  · exact (s _ (mem_union_left _ e)).symm
  · exact (s _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,e⟩))).symm
  exact n

end Radial
end Hex.Honey

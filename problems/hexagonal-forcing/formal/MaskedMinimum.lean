import FrontDAG

/-! Lower bounds with a prescribed set of payable coordinates. This
allows attaching a piece without charging twice for its input. -/
namespace Hex.Frontier
open Finset
open scoped Classical
variable {m a k z : ℕ} {i o : Fin m} {R : Matrix m} {b : Bool} {rows : List (Row m)}

def Floor (R : Matrix m) (a z k : ℕ) (rows : List (Row m)) : Bool :=
  match rows with
  | [] => false
  | p::_ => decide (p.free=a ∧ p.pending=z ∧ k ≤ Poly.first p.answer) && R.valid rows

theorem floor_lower (h : R.legal) (w : Floor R a z k rows=true) {I}
    (c : Closed R.rel (decode m a) I) :
    k ≤ (openPins R.rel (decode m a) (decode m z) I).card := by
  cases rows with
  | nil => contradiction
  | cons p t =>
    rw [Floor,Bool.and_eq_true,decide_eq_true_eq] at w
    obtain ⟨⟨u,g,v⟩,q⟩ := w
    by_contra! small
    have zero := Poly.under p.answer _ (small.trans_le v)
    have e := R.check_all h q p List.mem_cons_self (openPins R.rel (decode m a) (decode m z) I).card
    rw [u,g] at e
    have non : 0 < spectrum R.rel (decode m a) (decode m z)
        (openPins R.rel (decode m a) (decode m z) I).card :=
      card_pos.mpr ⟨I,slice_iff.mpr ⟨c,rfl⟩⟩
    exact non.ne' (e.trans zero)

/-- Every omitted coordinate is fixed at a value with no propagation. -/
theorem payable (h : R.legal) (w : Floor R a z k rows=true) {f}
    (l : OrderStates R.rel f)
    (silent : ∀ u ∉ decode m a, ∀ v, dir R.rel u (f u) v → v=u) :
    k ≤ (pins R.rel f ∩ decode m z).card := by
  let D := univ.filter fun u => f u=true
  have bits_f : bits D=f := funext fun u => Bool.eq_iff_iff.mpr (by simp [D])
  let I := D ∩ decode m a
  have c : Closed R.rel (decode m a) I := by
    refine ⟨inter_subset_right,?_⟩
    intro u hu v hv e
    have t := (mem_filter.mp (mem_inter.mp hu).1).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,l _ _ e t⟩,hv⟩
  apply (floor_lower h w c).trans
  apply card_le_card
  intro v g
  obtain ⟨x,y⟩ := mem_filter.mp g
  refine mem_inter.mpr ⟨?_,x⟩
  rw [mem_pins,← bits_f,← no_stop (closed_top.mpr (bits_f.symm ▸ l))]
  rintro ⟨u,_,d,e⟩
  by_cases t : u ∈ decode m a
  · have m : bits I u=bits D u := Bool.eq_iff_iff.mpr (by simp [I,t])
    exact y ⟨u,t,d,by rw [m];exact e⟩
  rw [bits_f] at e
  exact d (silent u t _ e)

theorem alternative (h : R.legal) (w : Floor R a z k rows=true) {f} {S : Finset (Fin m)}
    (l : OrderStates R.rel f)
    (silent : ∀ u ∉ decode m a, ∀ v, dir R.rel u (f u) v → v=u)
    (sz : S.card < k) :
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
    exact (not_le.mpr sz) ((payable h w l silent).trans (card_le_card small))
  unfold Identifies at y
  push Not at y
  obtain ⟨g,t,s,n⟩ := y
  refine ⟨g,t,fun u e => ?_,fun u e => ?_,?_⟩
  · exact (s _ (mem_union_left _ e)).symm
  · exact (s _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,e⟩))).symm
  exact n

end Hex.Frontier

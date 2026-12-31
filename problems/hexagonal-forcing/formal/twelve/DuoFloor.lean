import WeakGuard

/-! Charging only coordinates outside a fixed ideal. A false value
at a sink fixes every predecessor, so we test the remaining mask. -/
namespace Hex.Frontier
open Finset
open scoped Classical
variable {m a k : ℕ} {i : Fin m} {R : Matrix m} {rows : List (Row m)}

private theorem restricted (h : R.legal) (w : Floor R a a k rows=true) {f}
    (l : OrderStates R.rel f)
    (silent : ∀ u ∉ decode m a, ∀ v ∈ decode m a, dir R.rel u (f u) v → False) :
    k ≤ (pins R.rel f ∩ decode m a).card := by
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
  exact silent u t _ x e

theorem fixed_alternative (h : R.legal) (w : Floor R a a k rows=true) {f} {S : Finset (Fin m)}
    (l : OrderStates R.rel f)
    (silent : ∀ u ∉ decode m a, ∀ v ∈ decode m a, dir R.rel u (f u) v → False)
    (sz : S.card < k) :
    ∃ g, OrderStates R.rel g ∧ (∀ u ∈ S, g u=f u) ∧
      (∀ u ∉ decode m a, g u=f u) ∧ g ≠ f := by
  let U := S ∪ (univ \ decode m a)
  have y : ¬ Identifies (OrderStates R.rel) f U := by
    intro force
    have small : pins R.rel f ∩ decode m a ⊆ S := by
      intro u g
      obtain ⟨p,q⟩ := mem_inter.mp g
      exact (mem_union.mp (((R.law h).pin_iff l U).mp force p)).resolve_right
        (fun d => (mem_sdiff.mp d).2 q)
    exact (not_le.mpr sz) ((restricted h w l silent).trans (card_le_card small))
  unfold Identifies at y
  push Not at y
  obtain ⟨g,t,s,n⟩ := y
  refine ⟨g,t,fun u e => ?_,fun u e => ?_,?_⟩
  · exact (s _ (mem_union_left _ e)).symm
  · exact (s _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,e⟩))).symm
  exact n

theorem alternatives_at_sink (h : R.legal) (o : simple R i false)
    {k₀ k₁ : ℕ} {lo hi : List (Row m)}
    (d : ∀ u : Fin m, u ∉ decode m a ↔ R.rel u i)
    (s : Floor R a a k₀ lo=true) (t : Floor R (absent i) (absent i) k₁ hi=true)
    {f} {S : Finset (Fin m)} (l : OrderStates R.rel f)
    (q : S.card < if f i then k₁ else k₀) :
    ∃ g, OrderStates R.rel g ∧ (∀ u ∈ S, g u=f u) ∧ g i=f i ∧ g ≠ f := by
  cases e : f i with
  | false =>
    have b (u) (z : u ∉ decode m a) (v) (w : v ∈ decode m a) (p : dir R.rel u (f u) v) : False := by
      have r := (d u).mp z
      have x : f u=false := Bool.eq_false_iff.mpr fun j => e.symm.trans (l _ _ r j) |> Bool.false_ne_true
      rw [x] at p
      exact (d v).mpr ((R.law h).trans _ _ _ p r) w
    obtain ⟨g,r,y,j,n⟩ := fixed_alternative h s l b (S:=S) (by simpa [e] using q)
    exact ⟨g,r,y,(j i ((d i).mpr ((R.law h).refl _))).trans e,n⟩
  | true =>
    have b (u) (z : u ∉ decode m (absent i)) (v) (w : v ∈ decode m (absent i))
        (p : dir R.rel u (f u) v) : False := by
      obtain rfl : u=i := by simpa [absent,omit_bits] using z
      rw [e] at p
      exact z (quiet h o v p ▸ w)
    obtain ⟨g,r,y,j,n⟩ := fixed_alternative h t l b (S:=S) (by simpa [e] using q)
    exact ⟨g,r,y,(j i (by simp [absent,omit_bits])).trans e,n⟩

end Hex.Frontier

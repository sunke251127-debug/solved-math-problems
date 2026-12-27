import OpenLaw
import Extend

/-! A terminal strip of positive length adds no new choices. Any
test using its vertices can be projected to the matched seam. -/
namespace Hex.Honey.Charge
open Finset
open scoped Classical

noncomputable def expand (P : Patch) (f : State) : State :=
  splice P f (fun _ => f (B 0))

variable {P : Patch} {t r n : ℕ} {f g : State} {K : Finset V}
    {α : Type} {S : Finset α} {lab : α → State} {v : α → EndRow}

theorem inside (P : Patch) (f : State) : Same P (expand P f) f := splice_left _ _ _

theorem expand_legal (a : Perfect P) (z : Seam P (band t) 0) (u : 0<t)
    (l : Legal P f) : Legal (paste P (band t)) (expand P f) := by
  have b := legal_const (band t) (f (B 0))
  exact legal_paste.mpr ⟨l.eqOn a (inside _ _),b.eqOn (band_pm u) (splice_right z l b rfl)⟩

theorem only_left (a : Perfect P) (z : Seam P (band t) 0) (u : 0<t)
    (l : Legal (paste P (band t)) f) (m : Legal (paste P (band t)) g) (e : Same P f g) :
    Same (paste P (band t)) f g := by
  apply e.paste
  intro w h
  rw [constant_band u (legal_paste.mp l).2 _ h,constant_band u (legal_paste.mp m).2 _ h]
  exact e _ (black (a.adjacent _ _ z.mp))

theorem Listing.expand (a : Perfect P) (z : Seam P (band t) 0) (u : 0<t)
    (l : Listing P S lab) : Listing (paste P (band t)) S (Charge.expand P ∘ lab) := by
  constructor
  · exact fun x d => expand_legal a z u (l.legal x d)
  · intro g m
    obtain ⟨x,d,h⟩ := l.onto _ (legal_paste.mp m).1
    exact ⟨x,d,only_left a z u m (expand_legal a z u (l.legal _ d))
      (h.trans (inside _ _).symm)⟩
  intro x d y e h
  have eq : Same P (Charge.expand P (lab x)) (Charge.expand P (lab y)) :=
    fun v p => h v (live_union.mpr (.inl p))
  exact l.one _ d _ e (((inside _ _).symm.trans eq).trans (inside _ _))

theorem Fee.expand (a : Perfect P) (z : Seam P (band t) 0) (u : 0<t)
    (l : Legal P f) (k : Active P K) (x : Fee P f K n) :
    Fee (paste P (band t)) (Charge.expand P f) K n := by
  have m := expand_legal a z u l
  obtain ⟨⟨U,b,d⟩,j⟩ := x
  constructor
  · refine ⟨U,⟨fun y h => live_union.mpr (.inl (b.1 y h)),?_⟩,d⟩
    intro g e w y
    exact only_left a z u e m ((b.congr k (inside _ _)).2 g (legal_paste.mp e).1 w y)
  intro T p
  let take := fun w => if Live P.C w then w else B 0
  have q := black (a.adjacent _ _ z.mp)
  apply le_trans _ (card_image_le (s:=T) (f:=take))
  apply j
  constructor
  · intro y h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    unfold take
    split <;> assumption
  intro g e w y
  have same : Same (paste P (band t)) (Charge.expand P g) (Charge.expand P f) := by
    apply p.2 _ (expand_legal a z u e)
    · exact ((inside P g).on k).trans (w.trans ((inside P f).symm.on k))
    intro v h
    simpa only [take,Charge.expand,splice,apply_ite g,apply_ite f] using
      y (take v) (mem_image_of_mem take h)
  exact ((inside P g).symm.trans (show Same P (Charge.expand P g) (Charge.expand P f) from
    fun v h => same v (live_union.mpr (.inl h)))).trans (inside _ _)

theorem Record.expand (a : Perfect P) (z : Seam P (band t) 0) (u : 0<t)
    (l : Record P 0 S lab v) :
    Record (paste P (band t)) 0 S (Charge.expand P ∘ lab) v := by
  have q := black (a.adjacent _ _ z.mp)
  refine ⟨l.toListing.expand a z u,?_,?_,?_⟩
  · exact fun x d => (l.last x d).trans (inside _ _ _ q).symm
  · exact fun x d => (l.price x d).expand a z u (l.legal x d) (by simp [Active])
  exact fun x d => (l.pending x d).expand a z u (l.legal x d) (by simpa [Active] using q)

theorem OpenLaw.expand (a : Perfect P) (z : Seam P (band t) 0) (u : 0<t)
    (l : OpenLaw P r n) : OpenLaw (paste P (band t)) r n := by
  obtain ⟨α,S,f,v,g,y⟩ := l
  exact ⟨_,_,_,_,g.expand a z u,y⟩

end Hex.Honey.Charge

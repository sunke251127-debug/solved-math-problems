import Observations
import Spectrum
import Overlap

/-! From binary pinning at a legal state to the exact number of
vertices needed to force the associated maximum independent set. -/
namespace Hex.Honey.Charge
open Finset
open scoped Classical
variable {P : Patch} {M : Finset (Pt × Pt)} {A : Finset Pt} {f g : State}
    {j : ℕ} {S : Finset V}

theorem same_selected (p : Perfect P) (m : Named P M) (a : Legal P f) (b : Legal P g) :
    selected M f=selected M g ↔ Same P f g := by
  constructor
  · intro e v u
    have x := selected_iff p m a v
    rw [e,selected_iff p m b v,and_iff_right u,and_iff_right u] at x
    exact (show ∀ a b c : Bool, (b=c ↔ a=c) → a=b by decide) _ _ _ x
  intro z
  ext v
  rw [selected_iff p m a,selected_iff p m b]
  exact and_congr_right fun u => by rw [z _ u]

theorem representative (p : Perfect P) (f : State) {v : V} (d : Live P.C v) :
    ∃ u, Live P.C u ∧ u.1=f v ∧ ∀ g, Legal P g → g u=g v := by
  obtain ⟨w,t,s,h⟩ := pin_black p v d
  cases e : f v
  · obtain ⟨x,y,z,rfl|rfl⟩ := d
    · obtain ⟨y,m⟩ := (p.cover _ _ z).1
      exact ⟨W y,white (p.adjacent _ _ m),rfl,fun _ a => (a.2 _ _ m).symm⟩
    exact ⟨W y,white z,rfl,fun _ _ => rfl⟩
  exact ⟨w,t,s,h⟩

theorem Test.compel (p : Perfect P) (m : Named P M) (a : Legal P f)
    (c : P.C=areaOf A) (t : Test P f ∅ S) :
    ∃ T, Chart.compels A (selected M f) T ∧ T.card ≤ S.card := by
  have rep (v : V) : ∃ u, v ∈ S → Live P.C u ∧ u.1=f v ∧ ∀ g, Legal P g → g u=g v := by
    by_cases k : v ∈ S
    · obtain ⟨u,d⟩ := representative p f (t.1 v k)
      exact ⟨u,fun _ => d⟩
    exact ⟨v,fun h => (k h).elim⟩
  choose r h using rep
  refine ⟨S.image r,⟨?_,?_⟩,card_image_le⟩
  · intro u y
    obtain ⟨v,b,rfl⟩ := mem_image.mp y
    obtain ⟨l,x,o⟩ := h v b
    exact (selected_iff p m a _).mpr ⟨l,(o f a).trans x.symm⟩
  intro Y y z
  have w : Maximum P.C Y := by rw [c];exact y
  have b := truth_legal p m w
  have e := t.2 _ b on_empty (by
    intro v k
    obtain ⟨_,d,l⟩ := h v k
    exact (l _ b).symm.trans (((truth_mem _).mpr (z (mem_image_of_mem r k))).trans d))
  exact (truth_selected p m w).symm.trans ((same_selected p m b a).mpr e)

theorem test_of_compel (p : Perfect P) (m : Named P M) (a : Legal P f)
    (c : P.C=areaOf A) (t : Chart.compels A (selected M f) S) : Test P f ∅ S := by
  refine ⟨fun _ d => ((selected_iff p m a _).mp (t.1 d)).1,?_⟩
  intro g y _ z
  have w := selected_max p m y
  rw [c] at w
  apply (same_selected p m y a).mp
  apply t.2 _ w
  intro u h
  obtain ⟨l,e⟩ := (selected_iff p m a _).mp (t.1 h)
  exact (selected_iff p m y _).mpr ⟨l,(z _ h).trans e⟩

theorem Fee.price (p : Perfect P) (m : Named P M) (a : Legal P f)
    (c : P.C=areaOf A) (t : Fee P f ∅ j) : PinPrice A (selected M f) j := by
  have l : ∀ S, Chart.compels A (selected M f) S → j ≤ S.card :=
    fun S h => t.2 _ (test_of_compel p m a c h)
  obtain ⟨S,w,y⟩ := t.1
  obtain ⟨T,v,u⟩ := w.compel p m a c
  exact ⟨⟨T,v,le_antisymm (u.trans y) (l T v)⟩,l⟩

end Hex.Honey.Charge

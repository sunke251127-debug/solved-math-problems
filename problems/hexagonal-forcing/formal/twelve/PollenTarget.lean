import PollenRoster

/-! The five outputs are precisely the measured ternary data of the input. All correct classifiers on the row table have genuine geometric semantics. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}

open Grow Grow.Saddle.Gauge
variable {A : Finset Pt} {L R : List ℕ} {p : Scale}

def ReadsProfile (L : List ℕ) (t : Plan) :=
  ∀ A, Optimal A 10 → ∃ j : Fin 5, Trellis.Family j A ∧ (t.run (readout L A)).1=j.val

theorem link : ∀ i ∈ cases32, ∀ j : Fin 5,
    category i=j.val ↔ Trellis.Pattern (sheet (i+1)) j := by decide +kernel

theorem linked {j : Fin 5} (g : i ∈ cases32) (r : OfTree (i+1) A) :
    category i=j.val ↔ Trellis.Family j A :=
  (link i g j).trans (Trellis.by_tree r).symm

theorem reads (u : p.label=category) :
    Answers p L t ↔ ReadsProfile L t := by
  constructor
  · intro c A a
    obtain ⟨i,g,r⟩ := labels_exist a
    obtain ⟨j,e⟩ := Trellis.all a
    exact ⟨j,e,(c g r).trans (by rw [u];exact (linked g r).mpr e)⟩
  intro w A i g e
  obtain ⟨j,r,s⟩ := w A e.1
  rw [s,u]
  exact ((linked g e).mpr r).symm

theorem reads_tree :
    Answers (full R) L t ↔ Identifies L t := Iff.rfl

theorem readout_profile {D : World} (o : Optimal D.A 10) (a : ReadsProfile L t) :
    ∃ j : Fin 5, (t.run (readout L D.A)).1=j.val ∧ D.forkSizes=Trellis.book j := by
  obtain ⟨j,f,g⟩ := a _ o
  exact ⟨j,g,(Trellis.observed_iff o).mpr f⟩

end Books.Sections.Policy.Pollen
end Hex.Honey

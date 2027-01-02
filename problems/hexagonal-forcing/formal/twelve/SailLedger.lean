import BudVenue
import ShoreCount
import Quartic

/-! Assemble disjoint lists of centres. A rejected centre still requires a coverage proof. The centred fourth moment separates the surviving centres even when their inertias agree. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books
variable {V V' : List Page} {S T Q Q' : Stock} {a r : ℕ} {P : Finset Pt → Prop} {p₁ : Page}

def luminosity (D : List Pt) : ℤ := Quartic.light (Quartic.moment D.toFinset)

theorem by_light (h : ((V.map Page.base).map luminosity).Nodup) :
    (V.map Page.base).Pairwise Distinct := by
  refine List.Pairwise.imp ?_ (List.pairwise_map.mp h)
  exact fun ne c => ne c.fourth

structure Ledger (r d e a : ℕ) (S T Q : Stock) (V : List Page) : Prop where
  pages : ∀ p ∈ V, VerifiedPage (OfTree r) d e p
  route : ∀ {Z}, (∀ C ∈ V.flatMap Page.stock, C ∈ Z) → OnStock (Venue S T Z a) Q

theorem Ledger.empty (f : Venue S T [] a D) :
    Ledger r d e a S T [D] [] := by
  refine ⟨by simp,fun _ => OnStock.cons (f.mono ?_) (OnStock.nil _)⟩
  simp

theorem Ledger.sole (v : VerifiedPage (OfTree r) d e p₁) (f : Venue S T p₁.stock a D) :
    Ledger r d e a S T [D] [p₁] := by
  refine ⟨by simpa using v,?_⟩
  intro Z i
  exact OnStock.cons (f.mono (by simpa using i)) (OnStock.nil _)

theorem Ledger.add (l : Ledger r d e a S T Q V) (t : Ledger r d e a S T Q' V') :
    Ledger r d e a S T (Q++Q') (V++V') := by
  constructor
  · intro p i
    exact (List.mem_append.mp i).elim (l.pages p) (t.pages p)
  intro Z i
  rw [List.flatMap_append] at i
  exact (l.route fun _ m => i _ (List.mem_append_left _ m)).add
    (t.route fun _ m => i _ (List.mem_append_right _ m))

theorem Ledger.sum (w : Ledger r d e a S T Q V)
    (v : ((V.map Page.base).map luminosity).Nodup)
    (g : ∀ {Z}, OnStock (Venue S T Z a) Q → ∀ A, OfTree r A → Within Z A) :
    Result (OfTree r) (V.flatMap Page.stock) (total (V.map Page.score)) :=
  assemble w.pages (by_light v) (g (w.route (fun _ i => i)))

end Grow.Saddle.Gauge

end Hex.Honey

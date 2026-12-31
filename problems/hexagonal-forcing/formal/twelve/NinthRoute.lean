import NinthDesk
import TwoMarks

/-! Transport both marked sides by one lattice motion. The permission
to reverse their order is separate from the symmetry of an actual board. -/
namespace Hex.Honey.Grow
open Charge Frontier
set_option autoImplicit false
variable {S T Q Z : Stock} {A : List Pt} {n w m : ℕ} {rev : Bool}
  {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)} {f : V → Fin m}
  {B : List (Seat × Seat)} {G : List Pose} {pick : Fin m → Seat}

def Leads (S T Z : Stock) (n w : ℕ) (A : List Pt) : Prop :=
  ∀ (D : World) ⦃j : D.Area⦄ ⦃t u : D.Gate⦄,
    Optimal D.A 9 → D.Rates j t u n w → D.TwoSides j t u S T →
    Congruent A.toFinset (D.clip j) → Within Z D.A

theorem chart_route (same : rev=true → S=T)
    (id : Identified A R f) (check : Pruned R (depth n w) L P)
    (loc : ∀ x ∈ P, SeatsAt A f [x] [pick x.1])
    (screen : PairDesk A rev n w L P pick B G)
    (use : ∀ p ∈ B, JoinsAt Z A p.1 p.2 S T) :
    Leads S T Z n w A := by
  intro D j t u a r s h
  obtain ⟨_,F,e⟩ := h
  exact D.pair_at (by decide) a r s same id check loc screen use e

theorem by_chart {D : World} {j : D.Area} {t u : D.Gate}
    (a : Optimal D.A 9) (r : D.Rates j t u n w) (s : D.TwoSides j t u S T)
    (c : Within Q (D.clip j)) (v : OnStock (Leads S T Z n w) Q) : Within Z D.A := by
  obtain ⟨A,b,e⟩ := c
  exact v _ b D a r s e

theorem Leads.mono {U : Stock} (c : Leads S T Z n w A)
    (h : ∀ X ∈ Z, X ∈ U) : Leads S T U n w A := by
  intro D j t u a r s g
  obtain ⟨X,b,e⟩ := c D a r s g
  exact ⟨X,h X b,e⟩

theorem no_left {s t : Seat} (v : Accepts A s S []) : JoinsAt Z A s t S T := by
  intro X x b
  obtain ⟨_,n,_⟩ := v X x b
  contradiction

theorem no_right {s t : Seat} (v : Accepts A t T []) : JoinsAt Z A s t S T := by
  intro _ _ _ Y y b
  obtain ⟨_,n,_⟩ := v Y y b
  contradiction

end Hex.Honey.Grow

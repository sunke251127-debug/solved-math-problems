import PlateGroup
import BandPair
import PriceReading
import WordRead
import LeafRules

/-! A partition by two different fee pairs gives the exact multiplicity
of each spectrum. The comparison uses the complete coefficient functions. -/
namespace Hex.Honey.Grow
open Finset Charge World
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {k d e f g n m c : ℕ} {B E F G P Q U V S T : Stock} {v u : List ℤ}

theorem divide_wings (H : HeavyTables) (Z : DefectTables) (s : SingleSix)
    (p : 7≤k) (y : k≤10) (z : c≤J k)
    (options : ∀ i j : ℕ, j ≤ i → k=7+i+j → i=d ∧ j=e ∨ i=f ∧ j=g)
    (diff : readout k [d,e] ≠ readout k [f,g])
    (x : PlateGroup k c n P Q S v) (w : PlateGroup k c m U V T u)
    (nd : (v++u).Nodup)
    (r₁ : FeeRule d B) (r₂ : FeeRule e E) (r₃ : FeeRule f F) (r₄ : FeeRule g G)
    (h₁ : TailList B P) (h₂ : TailList E Q) (h₃ : TailList F U) (h₄ : TailList G V) :
    TwoBands k S T (readout k [d,e]) (readout k [f,g]) n m := by
  have l := frame_price r₁ r₂ h₁ h₂ x.joins
  have r := frame_price r₃ r₄ h₃ h₄ w.joins
  refine two_bands x.valid w.valid nd x.size w.size (by omega)
    (x.upper.weaken z) (w.upper.weaken z) diff ?_
  intro A a
  obtain ⟨M,t⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,t⟩
  have b := (D.joint_sites_of H Z p a.1).mp a
  obtain ⟨i,j,q,o,h⟩ := D.one_hub_pair p y a.1 b
  have eq := D.reading_law s p a.1 b (D.price_reading p y a.1 b h)
  rcases options i j q o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨l D o y a.1 h,eq⟩
  exact .inr ⟨r D o y a.1 h,eq⟩

end Hex.Honey.Grow

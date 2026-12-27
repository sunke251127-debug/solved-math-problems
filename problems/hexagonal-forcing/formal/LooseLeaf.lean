import LooseCore

/-! Place every port on the rim without requiring the maximum
perimeter. The compatibility test handles the extra room explicitly. -/
namespace Hex.Honey
open Finset
open scoped Classical
namespace Grow

def LooseTest (T : Stock) (q : ℕ) (B : List Pt) :=
  ∃ L U, Seat.covers B L=true ∧ Picks.generate Seat.clash L.length q L=U ∧
    ∀ V ∈ U, LeafTest T B V

end Grow

namespace World
open Grow
variable (D : World) {k n q : ℕ} {i : D.Area} {t : D.Gate} {T S : Stock}

theorem loose_leaf (hk : 3 ≤ k) (a : Optimal D.A k) (w : D.joint i={t})
    (d : (D.figures i).q=q) (c : (D.figures i).z=n) (p : 0<n)
    (lev : LooseLevel n S) (run : OnStock (LooseTest T q) S) : D.BranchList i t T := by
  have h := D.optimal_compact hk a i
  have r := ((D.sector i).bare_card h).trans c
  have s := card_pos.mp (show 0 < (D.sector i).core.card by omega)
  obtain ⟨B,b,_,F,e⟩ := lev.list ((D.sector i).core_flat s).linked r
  obtain ⟨L,U,y,rfl,all⟩ := run B b
  obtain ⟨pick,inj,u,x,f,m⟩ := (D.sector i).placed_list F h s e d y
  obtain ⟨V,v,o⟩ := Picks.cover Seat.clash m f x le_rfl
  exact D.leaf_of_model F hk a h w e ⟨pick,inj,u,o⟩ (all V v)

end World
end Hex.Honey

import ThreeCore
import Growth4
import Rings6

/-! Two exhaustive tests for oriented leaves. The six-port test reads
three phases of a tight rim. The five-port test allows slack and uses
all compatible subsets of the correct size. -/
namespace Hex.Honey
open Finset
namespace Grow
def Test5 (T : Stock) (B : List Pt) :=
  ∃ L U, Seat.covers B L=true ∧ Picks.generate Seat.clash L.length 5 L=U ∧
    ∀ V ∈ U, LeafTest T B V

def Test6 (T : Stock) (B : List Pt) :=
  ∃ L u v, Seat.check 6 B L u v=true ∧
    LeafTest T B (Lanes.lane 0 0 L) ∧
    LeafTest T B (Lanes.lane 0 1 L) ∧
    LeafTest T B (Lanes.lane 1 0 L)
end Grow

namespace World
open Grow
open scoped Classical
variable (D : World) {k : ℕ} {i : D.Area} {t : D.Gate} {T : Stock}

theorem optimal_compact (hk : 3 ≤ k) (a : Optimal D.A k) (i : D.Area) :
    (D.sector i).Compact :=
  D.compact_area (k:=k) (by omega) (a.2.2.1 ▸ D.firm (witness_iff D.A))
    (D.clean_min a.2.2.1 a.2.2.2).2.1 i

theorem leaf_five (hk : 3 ≤ k) (a : Optimal D.A k) (w : D.joint i={t})
    (q : (D.figures i).q=5) (run : ∀ v : Fin 3, Test5 T (triple v)) :
    D.BranchList i t T := by
  have h := D.optimal_compact hk a i
  have r := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at r
  have n : (D.sector i).core.card=3 := ((D.sector i).bare_card h).trans
    (show (D.figures i).z=3 by omega)
  have s := card_pos.mp (show 0 < (D.sector i).core.card by omega)
  obtain ⟨v,c,F,e⟩ := three_core ((D.sector i).core_flat s).linked n
  obtain ⟨L,U,y,rfl,all⟩ := run v
  obtain ⟨pick,inj,u,x,d,f⟩ := (D.sector i).placed_list F h s e q y
  obtain ⟨V,m,b⟩ := Picks.cover Seat.clash f d x le_rfl
  exact D.leaf_of_model F hk a h w e ⟨pick,inj,u,b⟩ (all V m)

theorem leaf_six (hk : 3 ≤ k) (a : Optimal D.A k) (w : D.joint i={t})
    (q : (D.figures i).q=6) (run : ∀ B ∈ pool4, Test6 T B) :
    D.BranchList i t T := by
  have h := D.optimal_compact hk a i
  have r := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at r
  have d : (D.figures i).D=0 := by omega
  have n : (D.sector i).core.card=4 := ((D.sector i).bare_card h).trans
    (show (D.figures i).z=4 by omega)
  obtain ⟨B,u,c,F,e⟩ := Grow.sector _ level4 h d n
  obtain ⟨L,x,y,f,b,g,j⟩ := run B u
  rcases ((D.sector i).arranged F h d e q f).2 with r|r|r
  · exact D.leaf_of_model F hk a h w e r b
  · exact D.leaf_of_model F hk a h w e r g
  exact D.leaf_of_model F hk a h w e r j

end World
end Hex.Honey

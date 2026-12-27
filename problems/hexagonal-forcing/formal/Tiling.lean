import TileMass
import TileKeys
import JointSteps

/-! Membership in a fixed bank of nineteen tiles, a count of the
small tiles, and distinct hues. No order-ideal counts or row tests
are used in this geometric characterization. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


open Grow

def Tiling (n : ℕ) :=
  n≤D.thirteens.card ∧ ∀ i, D.DistinctHues i ∧ Within tileBank (D.clip i)

theorem by_tiles (s : SingleSix) (hk : 7≤k) (a : Optimal D.A k) :
    (∀ i, D.PathSite i) ↔ D.Tiling ((k-3)/4) := by
  have h : 3≤k := by omega
  constructor
  · intro b
    have t := D.area_count_flat h a (fun i => (b i).flat)
    refine ⟨by rw [D.thirteens_eq h a,D.path_hubs h a b],fun i => ⟨(b i).unique,?_⟩⟩
    by_cases p : i ∈ D.hubs
    · exact tile_cases.mpr (.inl (D.four_cells h a p))
    have y := (b i).kind
    rw [if_neg p] at y
    exact (D.tile_mass s h a (b i).flat y.1 (D.joint_exists (by omega) i)).mp y.2
  rintro ⟨m,b⟩
  have f (i) := D.tile_flat s h a (i:=i) (b i).2
  have t := D.area_count_flat h a f
  intro i
  refine ⟨f i,(b i).1,?_⟩
  have v := D.quota_rule h a f m i
  split
  next p => rwa [if_pos p] at v
  next p =>
    rw [if_neg p] at v
    exact ⟨v,(D.tile_mass s h a (f i) v (D.joint_exists (by omega) i)).mpr (b i).2⟩

theorem Tiling.layout (s : SingleSix) (hk : 7≤k) (a : Optimal D.A k)
    (w : D.Tiling ((k-3)/4)) :
    D.OrderedPath ((k-3)/4) ∧ D.thirteens.card=(k-3)/4 ∧
      ∀ i, ∃! j : Fin tileBank.length, Congruent (tileBank.get j).toFinset (D.clip i) := by
  have b := (D.by_tiles s hk a).mpr w
  exact ⟨D.ordered_path hk a b,(D.thirteens_eq (by omega) a).symm ▸ D.path_hubs (by omega) a b,
    fun i => tile_unique.mp (w.2 i).2⟩

theorem joint_tiles_of (C : HeavyTables) (T : DefectTables) (s : SingleSix)
    (hk : 7≤k) (a : Optimal D.A k) :
    JointOptimal D.A k ↔ D.Tiling ((k-3)/4) :=
  (D.joint_sites_of C T hk a).trans (D.by_tiles s hk a)

end Hex.Honey.World

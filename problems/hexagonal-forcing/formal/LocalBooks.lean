import PositiveMass
import MatchedCharts
import ForkCold
import SharpShelf

/-! Every matched chart in the geometric cover has its own
kernel-checked row count. The small-defect cases use only the
inactive rows, without assuming which ports are shared. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


open Grow Charge
variable {U V : Stock} {c q z p : ℕ}

theorem within_cold (hk : 3≤k) (a : Optimal D.A k)
    (b : Within U (D.clip i)) (m : (n:ℤ)≤D.target i)
    (h : OnStock (fun L => ColdRule L n c) U) : c≤(D.cold i).card := by
  obtain ⟨L,g,y⟩ := b
  exact h L g hk a m (D.optimal_compact hk a i) y

theorem defect_target (hk : 3≤k) (a : Optimal D.A k) (w : 0<(D.figures i).D) :
    0≤D.target i := by
  have h := D.fee_rest hk a i
  have y := D.region_list hk a.2.2.1 a.2.2.2 i
  have v : 6≤(D.figures i).q+2*(D.figures i).D := by unfold Region.listed at y;omega
  have e := D.fee_cast hk a i
  rw [gap] at e
  omega

theorem check_loose (hk : 3≤k) (a : Optimal D.A k)
    (d : (D.figures i).q=q) (f : 0<(D.figures i).D)
    (r : (D.figures i).z=z) (p : 0<z)
    (lev : LooseLevel z V) (run : OnStock (LooseMatched U q) V)
    (h : OnStock (fun L => ColdRule L 0 c) U) : c≤(D.cold i).card :=
  D.within_cold hk a (D.matched_loose hk a d r p lev run) (D.defect_target hk a f) h

theorem check_rim (hk : 3≤k) (a : Optimal D.A k)
    (d : (D.figures i).q=q) (f : (D.figures i).D=0)
    (r : (D.figures i).z=z) (m : (n:ℤ)≤D.target i)
    (lev : Level z V) (run : OnStock (RimMatched U q) V)
    (h : OnStock (fun L => ColdRule L n c) U) : c≤(D.cold i).card := by
  have b := D.optimal_compact hk a i
  have j : (D.sector i).core.card=z := ((D.sector i).bare_card b).trans r
  exact D.within_cold hk a (D.matched_rim b j d f lev run) m h

theorem check_peaks (hk : 3≤k) (a : Optimal D.A k) (hp : 5≤p) (w : p≤6)
    (n : (D.figures i).q=2*p) (m : D.target i=(p:ℤ)) (d : (D.figures i).D=0)
    (lev : Level (3*p-5) V) (run : OnStock (Screen U p) V)
    (h : OnStock (fun L => PeakRule L p c) U) :
    D.Peak i c ∨ D.Beyond i c := by
  obtain ⟨L,g,y⟩ := D.peak_cover hk a hp w n m d lev run
  exact h L g hk a m.ge y

theorem defect_book {B₂ B₃ B₆ F G J : Stock}
    (l₂ : LooseLevel 2 B₂) (l₃ : LooseLevel 3 B₃) (l₆ : LooseLevel 6 B₆)
    (v₄ : OnStock (LooseMatched F 4) B₂) (v₅ : OnStock (LooseMatched G 5) B₃)
    (v₇ : OnStock (LooseMatched J 7) B₆) (p₄ : OnStock (fun L => ColdRule L 0 2) F)
    (p₅ : OnStock (fun L => ColdRule L 0 11) G) (p₇ : OnStock (fun L => ColdRule L 0 18) J) :
    DefectTables := by
  intro D k i hk a
  have y := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at y
  refine ⟨fun d f => ?_,fun d f => ?_,fun d f => ?_⟩
  · exact D.check_loose hk a d (by omega) (by omega) (by decide) l₂ v₄ p₄
  · exact D.check_loose hk a d (by omega) (by omega) (by decide) l₃ v₅ p₅
  exact D.check_loose hk a d (by omega) (by omega) (by decide) l₆ v₇ p₇

theorem heavy_book {B₇ B₁₀ B₁₃ F G J L : Stock}
    (l₇ : Level 7 B₇) (l₁₀ : Level 10 B₁₀) (l₁₃ : Level 13 B₁₃)
    (v₈ : OnStock (RimMatched F 8) B₇) (v₁₀ : OnStock (RimMatched G 10) B₁₀)
    (s₅ : OnStock (Screen J 5) B₁₀) (s₆ : OnStock (Screen L 6) B₁₃)
    (p₂ : OnStock (fun A => ColdRule A 2 10) F) (p₃ : OnStock (fun A => ColdRule A 3 35) F)
    (p₄ : OnStock (fun A => ColdRule A 4 70) G) (p₅ : OnStock (fun A => PeakRule A 5 2) J)
    (p₆ : OnStock (fun A => PeakRule A 6 4) L) : HeavyTables := by
  intro D k i hk a f
  have y := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at y
  refine ⟨fun q m => ?_,fun q m => ?_,fun q m => ?_,fun q m => ?_,fun q m => ?_⟩
  · exact D.check_rim hk a q f (by omega) (by omega) l₇ v₈ p₂
  · exact D.check_rim hk a q f (by omega) (by omega) l₇ v₈ p₃
  · exact D.check_rim hk a q f (by omega) (by omega) l₁₀ v₁₀ p₄
  · exact D.check_peaks (p:=5) hk a (by decide) (by decide) q m f l₁₀ s₅ p₅
  exact D.check_peaks (p:=6) hk a (by decide) (by decide) q m f l₁₃ s₆ p₆

end Hex.Honey.World

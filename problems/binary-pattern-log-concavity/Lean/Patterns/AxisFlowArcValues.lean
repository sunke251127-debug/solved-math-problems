import Patterns.AxisFlowArcCollect

/-!
# Recovering the exact three triples

For the marked and displaced rows it suffices
to require a positive score to the left and
two letters in the original word.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def ArcPanel.basic (c : Center) (z x : ℝ) :=
  A.collect c z x (fun i => arcWords c i z)

def ArcPanel.shifted (c : Center) (z x : ℝ) :=
  A.collect c z x (A.diffWave c z)

def ArcPanel.marked (c : Center) (z x : ℝ) :=
  A.collect c z x (A.rateWave c z)

theorem ArcPanel.basic_eq (c : Center) (hz : 0 ≤ z) (x : ℝ) :
    A.basic c z x = arcTriple c.k x (A.val c z) := by
  unfold ArcPanel.basic
  exact A.collect_eq (F:=fun i => arcWords c i z) (g:=A.val c z) c hz
    (arc_words c (c.k-1) z) (arc_words c c.k z) (arc_words c (c.k+1) z)
    (A.read_val c _ hz) (A.read_val c _ hz) (A.read_val c _ hz) x

theorem ArcPanel.shifted_eq (hk : 2 ≤ c.k) (hn : 2 ≤ c.n) (hz : 0 ≤ z)
    (h : Supported c z) (x : ℝ) :
    A.shifted c z x = arcTriple c.k x (A.change c z) := by
  unfold ArcPanel.shifted
  exact A.collect_eq (F:=A.diffWave c z) (g:=A.change c z) c hz
    (A.diff_series c (by omega : 1 ≤ c.k-1) z) (A.diff_series c c.hk z)
    (A.diff_series c (by omega : 1 ≤ c.k+1) z)
    (A.read_change hn (by omega) hz h.1) (A.read_change hn c.hk hz h.2.1)
    (A.read_change hn (by omega) hz h.2.2) x

theorem ArcPanel.marked_eq (hk : 2 ≤ c.k) (hn : 2 ≤ c.n) (hz : 0 < z)
    (h : Supported c z) (x : ℝ) :
    A.marked c z x = arcTriple c.k x (A.response c z) := by
  unfold ArcPanel.marked
  exact A.collect_eq (F:=A.rateWave c z) (g:=A.response c z) c hz.le
    (A.rate_series c (by omega : 1 ≤ c.k-1) z) (A.rate_series c c.hk z)
    (A.rate_series c (by omega : 1 ≤ c.k+1) z)
    (A.read_response hn (by omega) hz h.1) (A.read_response hn c.hk hz h.2.1)
    (A.read_response hn (by omega) hz h.2.2) x

end Patterns.Weighted.AxisFlow

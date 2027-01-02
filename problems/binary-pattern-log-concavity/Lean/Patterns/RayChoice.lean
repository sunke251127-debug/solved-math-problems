import Patterns.RayLaws

/-!
# The full order of a finite set of rational functions at large weights

Ties are retained by testing only strict comparisons. The polynomial
comparisons have finite algebraic subdivisions, including their values
at the cuts. Beyond the last cut the whole order is constant.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LastShift Filter Set

variable {P K J N : ℕ} {f : Law} {z : ℝ} {S : Set Law}

def Wins (S : Set Law) (f : Law) (z : ℝ) : Prop :=
  ∀ g ∈ S, ¬g.before f z

theorem wins_pieces (h : S.Finite) (f : Law) : Pieces (Wins S f) :=
  Pieces.all h (p:=fun g z => ¬g.before f z) fun g _ => (g.pieces f).neg

theorem wins_iff (h : Records P K J N z) (hz : 0 < z) (hf : f ∈ laws P K J N) :
    Wins (laws P K J N) f z ↔ IsGLB (scores P K J z) (f.value z) := by
  obtain ⟨y,hy,hl⟩ := h
  have he := lower_law hz hl hf
  constructor
  · intro hw
    obtain ⟨g,hg,hv⟩ := select_law hz hl.1
    have ht : f.value z ≤ g.value z :=
      not_lt.mp (mt (Law.compare (laws_den hg hz) (laws_den hf hz)).mpr (hw g hg))
    rw [le_antisymm (ht.trans_eq hv) he]
    exact hy
  intro hi g hg
  rw [Law.compare (laws_den hg hz) (laws_den hf hz),hi.unique hy]
  exact (lower_law hz hl hg).not_gt

theorem has_winner (h : Records P K J N z) (hz : 0 < z) :
    ∃ f ∈ laws P K J N, Wins (laws P K J N) f z := by
  obtain ⟨y,hy,hl⟩ := h
  obtain ⟨f,hf,he⟩ := select_law hz hl.1
  exact ⟨f,hf,(wins_iff ⟨y,hy,hl⟩ hz hf).mpr (he.symm ▸ hy)⟩

theorem final_piece {p : ℝ → Prop} (h : Pieces p) :
    ∀ᶠ z : ℝ in atTop, ∀ w ≥ z, p z ↔ p w := by
  obtain ⟨s,hs,_,he⟩ := h
  obtain ⟨U,hU⟩ := hs.bddAbove
  filter_upwards [eventually_gt_atTop U,eventually_gt_atTop (0:ℝ)] with z hz hh w hw
  exact he (Ici z) isPreconnected_Ici (fun _ hi => hh.trans_le hi)
    (fun _ hi ha => hz.not_ge (le_trans hi (hU ha))) z (mem_Ici.mpr (le_refl z)) w (mem_Ici.mpr hw)

theorem stable (h : S.Finite) :
    ∀ᶠ z : ℝ in atTop, ∀ f ∈ S, ∀ w ≥ z, Wins S f z ↔ Wins S f w :=
  (eventually_all_finite h).mpr fun f _ => final_piece (wins_pieces h f)

theorem eventual_law (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ f : Law, f.num.natDegree ≤ J+1 ∧ f.den.natDegree ≤ J+1 ∧
      (∀ z : ℝ, 0 < z → 0 < Polynomial.aeval z f.den) ∧
      ∀ᶠ z : ℝ in atTop, IsGLB (scores P K J z) (f.value z) := by
  obtain ⟨N,hN⟩ := eventually_complete hp hk hj
  obtain ⟨z,hz,hs,ht⟩ := (hN.and ((stable (laws_finite P K J N)).and
    (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨f,hf,he⟩ := has_winner (records hz) ht
  obtain ⟨ha,hb⟩ := laws_degree hj hf
  refine ⟨f,ha,hb,fun _ hu => laws_den hf hu,?_⟩
  filter_upwards [hN,eventually_ge_atTop z] with w hw hi
  exact (wins_iff (records hw) (ht.trans_le hi) hf).mp ((hs f hf w hi).mp he)

end Patterns.Weighted.Ray

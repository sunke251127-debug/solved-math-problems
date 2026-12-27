import PanelPorts
import Actual
import Exact

/-! A straight prefix can have any forcing number at least three.
Only its final two columns and terminal dimer are used later. -/
namespace Hex.Honey
open Finset Frontier
namespace WheelLine

open Cases
variable {h k : ℕ} {P : Patch}
def lastPair (p : Pt) : Tab := ⟨p,p+(0,-1)⟩
def shortAt (o p : Pt) : Prop := o.1-2 ≤ p.1 → p.2 ≤ o.2+3
instance (o) : DecidablePred (shortAt o) := fun _ => by unfold shortAt;infer_instance

def Entrance (h k : ℕ) : Prop := ∃ P, Ribbon P h k 0 start true initial

theorem entrance (r : Ready P h k 0) (e : WithinBand P.C (shortAt 0))
    (p : Port P (lastPair 0).cells (lastPair 0).node) : Entrance h k := by
  let F (u : Pt) := shortAt 0 u ∧ u.1 ≤ 0 ∧ (u.1=0 → u.2 ≤ 0)
  have z : Ribbon P h k 0 (lastPair 0) true F :=
    ⟨r.disk.flat,r.perfect,Centers.zero _,fun u m => ⟨e u m,r.last.2 _ m⟩,p,r.need⟩
  refine ⟨_,z.slide (-5,-1) ?_⟩
  intro u a
  simp only [F,shortAt,Prod.fst_zero,Prod.snd_zero,initial,Prod.fst_add,Prod.snd_add] at a ⊢
  omega

attribute [local instance 2500] Hex.Table.bounded

theorem short_prefix (hk : 3 ≤ k) (w : k < 7) : Entrance (H k) k := by
  have e := (main_result.2.2 k hk).1
  rw [e]
  rcases show k=3 ∨ k=4 ∨ k=5 ∨ k=6 by omega with rfl|rfl|rfl|rfl
  · exact entrance start3 (t3.toLayout.band (by unfold Layout.Fits;decide +kernel))
      (t3.toQuotientData.port _ valid3.order (by unfold QuotientData.checkPort;decide +kernel))
  · exact entrance start4 (t4.toLayout.band (by unfold Layout.Fits;decide +kernel))
      (t4.toQuotientData.port _ valid4.order (by unfold QuotientData.checkPort;decide +kernel))
  · exact entrance start5 (t5.toLayout.band (by unfold Layout.Fits;decide +kernel))
      (t5.toQuotientData.port _ valid5.order (by unfold QuotientData.checkPort;decide +kernel))
  · exact entrance start6 (t6.toLayout.band (by unfold Layout.Fits;decide +kernel))
      (t6.toQuotientData.port _ valid6.order (by unfold QuotientData.checkPort;decide +kernel))

theorem long_prefix (z : Ready P h k 0) : Entrance (h+35) (k+4) := by
  let T := t35.patch
  let o : Pt := (13,-2)
  have f : WithinBand T.C (shortAt o) :=
    t35.toLayout.band (by unfold Layout.Fits;decide +kernel)
  have a : Port T (lastPair o).cells (lastPair o).node :=
    t35.toQuotientData.port _ valid35.order (by unfold QuotientData.checkPort;decide +kernel)
  have b : Port (paste P T) (lastPair o).cells (lastPair o).node :=
    ⟨fun u h => Or.inr (a.inside u h),a.value,fun u => a.equal (legal_paste.mp u).2⟩
  apply entrance (z.step more)
  · intro p w
    change P.C (p- -o) ∨ T.C (p- -o) at w
    rcases w with m|m
    · have d := (z.last.2 _ m).1
      simp only [o,shortAt,Prod.fst_neg,Prod.fst_sub,Prod.fst_zero,Prod.snd_zero] at d ⊢
      omega
    have d := f _ m
    simp only [o,shortAt,Prod.fst_neg,Prod.fst_sub,Prod.snd_neg,Prod.snd_sub,
      Prod.fst_zero,Prod.snd_zero] at d ⊢
    omega
  exact b.slide (-o)

theorem prefix_exists (p : 3 ≤ k) : Entrance (H k) k := by
  by_cases w : k < 7
  · exact short_prefix p w
  obtain ⟨l,rfl⟩ : ∃ l, k=l+4 := ⟨k-4,by omega⟩
  have a : 3 ≤ l := by omega
  obtain ⟨P,r⟩ := build_exact l a
  rw [(main_result.2.2 l a).2.2.2.2,formula]
  exact long_prefix r

end WheelLine
end Hex.Honey

import FlagRows
import CountMoves

/-! Two neighbouring regions charge their common coordinate once,
and only if both permit it to be reversed. -/
namespace Hex.Honey
open Finset
open scoped Classical

def stitch (x y : Flag) (m n : ℕ) : ℕ :=
  (m-x.2.toNat)+(n-y.2.toNat)+(if x.2 ∧ y.2 then 1 else 0)

def foldBill (B : List Bill) (F : Rate) : Rate := fun y n =>
  (B.map fun a => if a.2.1.1=y.1 then F a.1 (stitch a.2.1 y a.2.2 n) else 0).sum

end Hex.Honey

namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {i j : D.Area} {t u : D.Gate}
variable {s g : D.Block → Bool} {b x : D.Block} {S T : Finset D.Area}

noncomputable def payout (S : Finset D.Area) (t : D.Gate) (F : Rate) :=
  ∑ s ∈ D.forms S, F (D.flagAt S t s) (D.movable S s).card

theorem flag_cut (S : Finset D.Area) (t : D.Gate) (s) :
    (D.movable S s).card-(D.flagAt S t s).2.toNat=((D.movable S s).erase t.val).card := by
  by_cases h : t.val ∈ D.movable S s
  · rw [card_erase_of_mem h]; simp [flagAt,h]
  rw [erase_eq_of_notMem h];simp [flagAt,h]

variable (m : i ∈ S) (w : D.ties S i={t}) (r : s ∈ D.forms (S.erase i))
    (a : g ∈ D.rows i) (e : g t.val=s t.val)
include m w r a e in
theorem stitch_price :
    (D.movable S (D.uniteRow i (s,g))).card=
      stitch (D.flagAt {i} t g) (D.flagAt (S.erase i) t s)
        (D.movable {i} g).card (D.movable (S.erase i) s).card := by
  rw [D.moves_count m w r a e,stitch,D.flag_cut,D.flag_cut]
  simp only [flagAt,decide_eq_true_iff]

include m w r a e in
theorem same_input (h : u ∈ D.joint i) (n : u ≠ t) :
    D.flagAt S u (D.uniteRow i (s,g))=D.flagAt {i} u g := by
  have y := (D.near ..).mpr (D.at_joint.mp h).1
  apply Prod.ext
  · exact D.same_active.mpr (D.unite_right i s g _ y)
  apply Bool.eq_iff_iff.mpr
  simp only [flagAt,decide_eq_true_iff]
  exact D.move_left m w r a e y (fun f => n (Subtype.ext f))

include m w in
theorem payout_step (h : u ∈ D.joint i) (F : Rate)
    (c : u ≠ t ∨ ∀ x y n, F x n=F y n) {B : List Bill} (q : D.Bills i u t B) :
    D.payout S u F=D.payout (S.erase i) t (foldBill B F) := by
  obtain ⟨p,l⟩ := D.split_rows m w
  rw [payout,payout,p,sum_image l,rowPairs,sum_filter,sum_product]
  refine sum_congr rfl (fun s r => ?_)
  rw [foldBill,← q]
  refine sum_congr rfl (fun g a => ?_)
  simp only [gateBill,show ∀ V x, (D.flagAt V t x).1=D.activeAt t x from fun _ _ => rfl,
    D.same_active]
  by_cases e : g t.val=s t.val
  · rw [if_pos e,if_pos e,D.stitch_price m w r a e]
    rcases c with n|f
    · rw [D.same_input m w r a e h n]
    exact f _ _ _
  rw [if_neg e,if_neg e]

end Hex.Honey.World

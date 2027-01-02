import DeckMin
import DeckSpareAll

/-! Complete catalogues of minimal tests and blockers, including erasure and one-error guarantees. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Panels
open World
variable {s t : Finset ℕ} {F C : Tests} {u v : List ℕ} {x : ℕ}
set_option maxRecDepth 24000
set_option maxHeartbeats 21000000
def tests := classes keys
def losses := classes obstacles
def safe := classes singles

def distribution (B : Finset (Finset ℕ)) (L : List ℕ) :=
  L.map fun i => (B.filter fun s => s.card=i).card

theorem catalogue (s : Finset ℕ) :
    (Minimal Resolves s ↔ s ∈ tests) ∧
    (Minimal Blocks s ↔ s ∈ losses) ∧
    (Resolves s ↔ Contained s keys) ∧
    (Blocks s ↔ Contained s obstacles) := by
  rw [tests,losses,mem_classes,mem_classes]
  exact ⟨duality.min_resolving,duality.min_blocking,duality.resolving,duality.blocking⟩

theorem one_loss (s : Finset ℕ) : Spare Resolves s ↔ Meets s risks :=
  simplify_spare (fun _ => duality.clauses) (by decide +kernel) forward_one back_one s

theorem one_table : Matches (Spare Resolves) risks singles :=
  ⟨one_loss,fun p => covered robust_valid p,sound_safe⟩

theorem safe_catalogue (s : Finset ℕ) :
    (Minimal (Spare Resolves) s ↔ s ∈ safe) ∧
    (Spare Resolves s ↔ Contained s singles) := by
  rw [safe,mem_classes]
  exact ⟨one_table.minimal,one_table.chosen⟩

theorem survive_ten (s : Finset ℕ) :
    (Spare Resolves s ∧ s.card≤10) ↔
    s.card=10 ∧ ∃ u ∈ shortestSafe, s=u.toFinset :=
  spare_bound one_table (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem two_losses (s : Finset ℕ) : Spare (Spare Resolves) s ↔ alphabet.toFinset ⊆ s :=
  (simplify_spare one_loss (by decide +kernel) forward_two back_two s).trans all_letters

theorem repair (s : Finset ℕ) : Corrects s ↔ alphabet.toFinset ⊆ s :=
  repair_iff.trans (two_losses s)

theorem repair_seventeen (s : Finset ℕ) :
    (Corrects s ∧ s.card≤17) ↔ s=alphabet.toFinset := by
  have g : alphabet.toFinset.card=17 :=
    (List.toFinset_card_of_nodup (by decide : alphabet.Nodup)).trans (by decide)
  rw [repair]
  exact ⟨fun p => (eq_of_subset_of_card_le p.1 (p.2.trans_eq g.symm)).symm,
    fun p => p.symm ▸ ⟨Finset.Subset.refl _,g.le⟩⟩

theorem three_impossible (s : Finset ℕ) : ¬Spare (Spare (Spare Resolves)) s := by
  intro h
  exact notMem_erase 2 s ((two_losses _).mp (h 2) (List.mem_toFinset.mpr (by decide)))

theorem lost_and_wrong (s : Finset ℕ) : ¬Spare Corrects s :=
  fun h => three_impossible s (fun i => repair_iff.mp (h i))

theorem frequencies :
    tests.card=574 ∧ distribution tests [6,7,8,9,10]=[4,56,136,274,104] ∧
    losses.card=62 ∧ distribution losses [3,4,5]=[16,36,10] ∧
    safe.card=89 ∧ distribution safe [10,11,12,16]=[16,56,16,1] := by
  simp only [tests,losses,safe,distribution,List.map_cons,List.map_nil,
    groups.1.total,groups.2.total,safe_order.total,
    groups.1.at_size,groups.2.at_size,safe_order.at_size]
  decide +kernel

end Books.Sections.Panels

end Hex.Honey

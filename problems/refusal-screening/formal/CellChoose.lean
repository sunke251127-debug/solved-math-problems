import CellBudget
import RouteSupport

/-! Choose one route for each pivotal middle vertex in the original
three-layer model. The selected contacts need not preserve the minimum
cut size. All the selected witnesses are preserved. -/
namespace Screening.Cells
open Finset Layers Layers.Seat

variable {σ : Type} [DecidableEq σ] {D : Layers.Net σ} {M : Finset σ}
    {f g : σ → σ} {i j x y : σ} {K : ℕ}

def Chosen (D : Layers.Net σ) (M : Finset σ) (K : ℕ) (f g : σ → σ) : Prop :=
  ∀ y ∈ M, D.route (f y) y (g y) ∧
    ∃ T : Finset σ, T.card ≤ K ∧ Blocks D T ∧ f y ∉ T ∧ g y ∉ T

def branch (M : Finset σ) (f : σ → σ) (i : σ) :=
  M.filter fun y => f y = i

def support (M : Finset σ) (f g : σ → σ) (i : σ) :=
  (branch M f i).image g

def groupAt (M : Finset σ) (f g : σ → σ) (i j : σ) :=
  (branch M f i).filter fun y => g y = j

theorem group_iff : y ∈ groupAt M f g i j ↔ y ∈ M ∧ f y = i ∧ g y = j := by
  simp [groupAt,branch,and_assoc]

theorem support_iff : j ∈ support M f g i ↔ ∃ y ∈ M, f y = i ∧ g y = j := by
  simp [support,branch,and_assoc]

theorem total_groups {I : Finset σ} (p : ∀ y ∈ M, f y ∈ I) (g : σ → σ) :
    M.card = ∑ i ∈ I, ∑ j ∈ support M f g i, (groupAt M f g i j).card := by
  have e : Set.MapsTo f (↑M : Set σ) (↑I : Set σ) := fun y h => p y h
  rw [card_eq_sum_card_fiberwise e]
  exact sum_congr rfl fun i _ => card_eq_sum_card_image g (branch M f i)

theorem choose_routes (h : ∀ y ∈ M, D.col y = middle ∧ Pivotal D K y) :
    ∃ f g, Chosen D M K f g := by
  have get (y : σ) : ∃ i j, y ∈ M → D.route i y j ∧
      ∃ T : Finset σ, T.card ≤ K ∧ Blocks D T ∧ i ∉ T ∧ j ∉ T := by
    by_cases m : y ∈ M
    · obtain ⟨mid,p⟩ := h y m
      obtain ⟨T,b,hit,missed,_⟩ := p.witness
      obtain ⟨i,z,j,r,no,out,last⟩ := miss missed
      obtain ⟨l,_,q⟩ := D.valid r
      have li : i ≠ y := by intro e; rw [e,mid] at l; contradiction
      have rj : j ≠ y := by intro e; rw [e,mid] at q; contradiction
      have nt : i ∉ T := fun u => no (mem_erase.mpr ⟨li,u⟩)
      have mt : j ∉ T := fun u => last (mem_erase.mpr ⟨rj,u⟩)
      have eq : z = y := by
        by_contra d
        have zz := ((hit r).resolve_left nt).resolve_right mt
        exact out (mem_erase.mpr ⟨d,zz⟩)
      subst z
      exact ⟨i,j,fun _ => ⟨r,T,b,hit,nt,mt⟩⟩
    exact ⟨y,y,fun e => (m e).elim⟩
  choose f g W using get
  exact ⟨f,g,fun y m => W y m⟩

theorem group_forced (h : Chosen D M K f g) {T : Finset σ} (hit : Blocks D T)
    (l : i ∉ T) (r : j ∉ T) : groupAt M f g i j ⊆ T := by
  intro y my
  obtain ⟨m,a,b⟩ := group_iff.mp my
  have path := (h y m).1
  rw [a,b] at path
  exact ((hit path).resolve_left l).resolve_right r

end Screening.Cells

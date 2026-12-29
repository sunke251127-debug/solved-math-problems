import RegionRows

/-! Lower bound on the number of local choices from the two
families of extremal blocks. No geometric list is needed. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
variable (D : World) {i j r : D.Area} {t u : D.Gate} {k : ℕ}
variable {S : Finset D.Area} {f g : D.Block → Bool}
set_option maxHeartbeats 1000000


noncomputable def sourcesRow (i : D.Area) (X : Finset D.Block) :=
  fun b => decide (b ∈ D.sites i ∧ (b ∉ D.ports true i ∨ b ∈ X))

noncomputable def sinksRow (X : Finset D.Block) :=
  fun b => decide (b ∈ X)

theorem sources_ok (i : D.Area) (X) : D.sourcesRow i X ∈ D.rows i := by
  rw [D.in_rows]
  refine ⟨?_,fun b h => by simp [sourcesRow,h]⟩
  intro x u y v h e
  by_cases q : y ∈ D.ports true i
  · have g : First D.le y := mem_minima.mp (D.atPort.mp q).2
    exact (g _ h) ▸ e
  simp [sourcesRow,v,q]

theorem sinks_ok {X} (v : X ⊆ D.ports false i) : D.sinksRow X ∈ D.rows i := by
  rw [D.in_rows]
  refine ⟨?_,fun b h => decide_eq_false (fun e => h (D.atPort.mp (v e)).1)⟩
  intro x _ y _ h e
  have g : First (Rev D.le) x := mem_minima.mp (D.atPort.mp (v (of_decide_eq_true e))).2
  exact (g _ h).symm ▸ e

theorem two_cubes (s : D.Separated) (i : D.Area) :
    2^(D.ports true i).card+2^(D.ports false i).card ≤ (D.rows i).card+1 := by
  let A := (D.ports true i).powerset.erase ∅
  let B := (D.ports false i).powerset
  have high {X} (u : X ∈ A) := mem_powerset.mp (mem_erase.mp u).2
  have low {X} (u : X ∈ B) := mem_powerset.mp u
  have l : A.image (D.sourcesRow i) ⊆ D.rows i := image_subset_iff.mpr (fun X _ => D.sources_ok i X)
  have r : B.image D.sinksRow ⊆ D.rows i := image_subset_iff.mpr (fun _ y => D.sinks_ok (low y))
  have l₁ : Set.InjOn (D.sourcesRow i) (↑A) := by
    intro X x Y y e
    ext b
    by_cases w : b ∈ D.ports true i
    · have v := (D.atPort.mp w).1
      simpa [sourcesRow,w,v] using congrFun e b
    exact iff_of_false (fun q => w (high x q)) (fun q => w (high y q))
  have r₁ : Function.Injective D.sinksRow := by
    intro X Y e
    ext b
    simpa [sinksRow] using congrFun e b
  have d : Disjoint (A.image (D.sourcesRow i)) (B.image D.sinksRow) := by
    apply disjoint_left.mpr
    intro f u v
    obtain ⟨X,x,rfl⟩ := mem_image.mp u
    obtain ⟨Y,y,e⟩ := mem_image.mp v
    obtain ⟨b,bx⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp x).1
    have w := high x bx
    have by' : b ∈ Y := by simpa [sinksRow,sourcesRow,bx,(D.atPort.mp w).1] using congrFun e b
    exact disjoint_left.mp s (D.atPort.mp w).2 (D.atPort.mp (low y by')).2
  have f := card_le_card (union_subset l r)
  rw [card_union_of_disjoint d,card_image_of_injOn l₁,card_image_of_injective _ r₁] at f
  have a : A.card=(D.ports true i).powerset.card-1 :=
    card_erase_of_mem (mem_powerset.mpr (empty_subset _))
  rw [a,card_powerset] at f
  unfold B at f
  rw [card_powerset] at f
  omega

theorem low_rows (s : D.Separated) (i : D.Area) :
    ((D.figures i).q=2 → 3≤(D.rows i).card) ∧
    ((D.figures i).q=4 → 7≤(D.rows i).card) ∧
    ((D.figures i).q=5 → 11≤(D.rows i).card) ∧
    ((D.figures i).q=6 → 15≤(D.rows i).card) ∧
    ((D.figures i).q=7 → 23≤(D.rows i).card) := by
  have a := D.two_cubes s i
  have x : (D.figures i).q=(D.ports true i).card+(D.ports false i).card := D.ports_count s i true
  generalize (D.ports true i).card=p at *
  generalize (D.ports false i).card=q at *
  have b : ∀ t u : Fin 8, let v := 2^t.val+2^u.val;
      (t.val+u.val=2 → 4≤v) ∧ (t.val+u.val=4 → 8≤v) ∧ (t.val+u.val=5 → 12≤v) ∧
      (t.val+u.val=6 → 16≤v) ∧ (t.val+u.val=7 → 24≤v) := by decide +kernel
  by_cases h : p<8 ∧ q<8
  · have o := b ⟨p,h.1⟩ ⟨q,h.2⟩
    dsimp at o
    omega
  omega

end Hex.Honey.World

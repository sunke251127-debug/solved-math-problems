import DeckReport

/-! An exact optimization rule for every finite ban list, including a table for the loss of each individual position. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Panels
open World
variable {s t : Finset ℕ} {F C : Tests} {u v : List ℕ} {x : ℕ}
set_option maxRecDepth 32000
set_option maxHeartbeats 26000000
variable {P : Finset ℕ → Prop} {B : List ℕ} {n : ℕ}

def Cheapest (P : Finset ℕ → Prop) (B : List ℕ) (n : ℕ) : Prop :=
  (∃ s : Finset ℕ, P s ∧ Avoids s B ∧ s.card=n) ∧
  ∀ s : Finset ℕ, P s → Avoids s B → n≤s.card

def Forecast (C : Tests) (B : List ℕ) (n : ℕ) : Prop :=
  (∃ u ∈ C, (∀ i ∈ u, i ∉ B) ∧ u.length=n) ∧
  ∀ u ∈ C, (∀ i ∈ u, i ∉ B) → n≤u.length

instance (C : Tests) (B : List ℕ) (n : ℕ) : Decidable (Forecast C B n) := by
  unfold Forecast
  infer_instance

theorem cheap_iff (c : Arranged C) (p : ∀ s, P s ↔ Contained s C) :
    Cheapest P B n ↔ Forecast C B n := by
  have e (u) (h : u ∈ C) : P u.toFinset :=
    (p _).mpr ⟨u,h,fun _ m => List.mem_toFinset.mpr m⟩
  have v (u : List ℕ) (a : ∀ i ∈ u, i ∉ B) : Avoids u.toFinset B :=
    fun _ h => a _ (List.mem_toFinset.mp h)
  constructor
  · rintro ⟨⟨s,x,y,w⟩,l⟩
    have m : ∀ u ∈ C, (∀ i ∈ u, i ∉ B) → n≤u.length := by
      intro u h z
      exact (l _ (e u h) (v u z)).trans_eq (List.toFinset_card_of_nodup (c.simple _ h))
    obtain ⟨u,h,j⟩ := (p _).mp x
    have a : ∀ i ∈ u, i ∉ B := fun _ i => y _ (j _ i)
    have d : u.toFinset ⊆ s := fun _ i => j _ (List.mem_toFinset.mp i)
    have r := card_le_card d
    rw [w,List.toFinset_card_of_nodup (c.simple _ h)] at r
    exact ⟨⟨u,h,a,le_antisymm r (m _ h a)⟩,m⟩
  rintro ⟨⟨u,h,x,y⟩,m⟩
  refine ⟨⟨_,e u h,v u x,(List.toFinset_card_of_nodup (c.simple _ h)).trans y⟩,?_⟩
  intro s g a
  obtain ⟨t,w,b⟩ := (p _).mp g
  have q : t.toFinset ⊆ s := fun _ i => b _ (List.mem_toFinset.mp i)
  have f := m _ w (fun _ i => a _ (b _ i))
  rw [← List.toFinset_card_of_nodup (c.simple _ w)] at f
  exact f.trans (card_le_card q)

theorem ordinary_ban : Cheapest Resolves B n ↔ Forecast keys B n :=
  cheap_iff groups.2 (fun _ => duality.resolving)

theorem robust_ban : Cheapest (Spare Resolves) B n ↔ Forecast singles B n :=
  cheap_iff safe_order (fun _ => one_table.chosen)

def standard (x : ℕ) := if x=2 then 8 else if x ∈ [51,64,81] then 7 else 6

def tolerant (x : ℕ) :=
  if x=2 then 16 else if x=81 then 12 else if x ∈ [42,51,59] then 11 else 10

theorem missing_one :
    ∀ x ∈ alphabet, Cheapest Resolves [x] (standard x) ∧
      Cheapest (Spare Resolves) [x] (tolerant x) := by
  simp only [ordinary_ban,robust_ban]
  decide +kernel

theorem without_private (h : 2 ∉ s) :
    Spare Resolves s ↔ alphabet.toFinset.erase 2 ⊆ s := by
  have f : ∀ u ∈ singles, 2 ∉ u → u=[7,16,20,24,29,33,37,42,46,51,55,59,64,68,72,81] := by
    decide +kernel
  rw [one_table.chosen]
  constructor
  · rintro ⟨u,p,v⟩
    have y := f u p (fun a => h (v 2 a))
    subst u
    intro i w
    have e := mem_erase.mp w
    exact v i ((List.mem_cons.mp (List.mem_toFinset.mp e.2)).resolve_left e.1)
  intro b
  refine ⟨[7,16,20,24,29,33,37,42,46,51,55,59,64,68,72,81],by decide +kernel,?_⟩
  intro i e
  have z : i≠2 := by rintro rfl; revert e; decide
  exact b (mem_erase.mpr ⟨z,List.mem_toFinset.mpr (List.mem_cons_of_mem _ e)⟩)

end Books.Sections.Panels

end Hex.Honey

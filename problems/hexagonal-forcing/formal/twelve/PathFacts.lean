import PathMask
import TideIndex

/-! Oracle instances are the actual directed counts on optimal drawings. Every index is attainable even when only asymmetric drawings are admitted. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

variable {b : Capsule} {A : Finset Pt} {L : List ℕ} {C : List Column}

def values (i : ℕ) := (samples[i]?).getD []

def series (L : List ℕ) : Survey :=
  fun i m => if m ∈ L then 0 else (values i).count m

noncomputable def readout (L : List ℕ) (A : Finset Pt) : Signal := fun m =>
  if m ∈ L then 0 else
    ((Shores.anchors A).filter (fun x => (Shores.detach A x).card=m)).card

def Includes (C : List Column) (L : List ℕ) :=
  ∀ s ∈ samples, ∀ m ∈ s, m ∈ L ∨ ∃ z ∈ C, z.size=m

instance (C : List Column) (L : List ℕ) : Decidable (Includes C L) := by
  unfold Includes
  infer_instance

theorem Desks.of_table (v : ∀ z ∈ C, z.matches (series L)) (p : Includes C L) :
    Desks (series L) C := by
  refine ⟨v,?_⟩
  intro m x i _
  unfold series
  split
  · rfl
  next h =>
    apply List.count_eq_zero_of_not_mem
    intro q
    unfold values at q
    cases e : samples[i]? with
    | none => simp [e] at q
    | some s =>
      rw [e] at q
      exact x ((p _ (List.mem_of_getElem? e) _ q).resolve_left h)

def Correlates (i : ℕ) (b : Capsule) := b.1=sheet (i+1) ∧ values i=b.2.2

instance (i : ℕ) (b : Capsule) : Decidable (Correlates i b) := by
  unfold Correlates
  infer_instance

set_option maxHeartbeats 9000000 in
theorem numbered : ∀ i ∈ cases32, ∃ b ∈ album, Correlates i b := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem covered : ∀ b ∈ album, ∃ i ∈ cases32, Correlates i b := by decide +kernel

theorem on_shape (a : Exhibits A (sheet (i+1))) (g : i ∈ cases32) :
    readout L A=series L i := by
  obtain ⟨M,m⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,m⟩
  obtain ⟨b,t,e,w⟩ := numbered _ g
  rw [← e] at a
  funext n
  unfold readout series
  rw [w, Shores.indexed_count (D:=D) (by decide : 3≤10) a.1,
    entry_tally (D:=D) t a]

theorem realized (g : i ∈ cases32) : ∃ A, Asymmetric A ∧ Exhibits A (sheet (i+1)) := by
  obtain ⟨b,h,e,_⟩ := numbered _ g
  have z : sheet (i+1) ∈ shelf := by
    rw [← e,← album_all]
    exact List.mem_map_of_mem h
  obtain ⟨D,q,w⟩ := asymmetric_world z
  exact ⟨_,w,q⟩

theorem labels_exist (q : Optimal A 10) : ∃ i ∈ cases32, Exhibits A (sheet (i+1)) := by
  obtain ⟨M,m⟩ := q.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr q.1,m⟩
  obtain ⟨b,u,c⟩ := exhibit_entry (D:=D) q
  obtain ⟨i,g,e,_⟩ := covered _ u
  exact ⟨i,g,e ▸ (show Exhibits A b.1 from c)⟩

def Identifies (L : List ℕ) (t : Plan) :=
  ∀ ⦃A : Finset Pt⦄ ⦃i⦄, i ∈ cases32 → Exhibits A (sheet (i+1)) → (t.run (readout L A)).1=i

theorem identifies_iff {t : Plan} :
    Identifies L t ↔ t.Correct (series L) cases32 := by
  refine ⟨fun w i p => ?_,fun g _ i p h => ?_⟩
  · obtain ⟨A,_,h⟩ := realized p
    rw [← on_shape h p]
    exact w p h
  rw [on_shape h p]
  exact g i p

theorem time_iff {t : Plan} :
    t.Bounded (series L) cases32 d ↔
    ∀ A, Optimal A 10 → (t.run (readout L A)).2≤d := by
  refine ⟨fun w A h => ?_,fun w i p => ?_⟩
  · obtain ⟨i,g,e⟩ := labels_exist h
    rw [on_shape e g]
    exact w i g
  obtain ⟨A,_,h⟩ := realized p
  rw [← on_shape h p]
  exact w _ h.1

end Books.Sections.Policy

end Hex.Honey

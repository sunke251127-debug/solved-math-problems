import DeckMeasure

/-! All one-position erasures, including uninformative positions outside the table. Every row splits into clauses indexed by the position that went missing. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Panels
open World
variable {s t : Finset ℕ} {F C : Tests} {u v : List ℕ} {x : ℕ}

variable {P : Finset ℕ → Prop} {L : Tests}

def Spare (P : Finset ℕ → Prop) (s : Finset ℕ) := ∀ x, P (s.erase x)

def tighten (F : Tests) := F.flatMap fun u => u.map fun i => u.filter fun j => j != i

def Includes (F C : Tests) := ∀ u ∈ F, ∃ v ∈ C, ∀ i ∈ v, i ∈ u

instance (F C : Tests) : Decidable (Includes F C) := by unfold Includes; infer_instance

theorem Includes.meet (e : Includes F C) (p : Meets s C) : Meets s F := by
  intro u a
  obtain ⟨v,g,w⟩ := e u a
  obtain ⟨x,m,z⟩ := p v g
  exact ⟨x,w x m,z⟩

theorem spare_clauses (p : ∀ t, P t ↔ Meets t F) (h : ∀ u ∈ F, u≠[]) :
    Spare P s ↔ Meets s (tighten F) := by
  constructor
  · intro r v a
    obtain ⟨u,g,w⟩ := List.mem_flatMap.mp a
    obtain ⟨i,y,rfl⟩ := List.mem_map.mp w
    obtain ⟨x,b,d⟩ := (p _).mp (r i) u g
    obtain ⟨n,m⟩ := mem_erase.mp d
    exact ⟨x,List.mem_filter.mpr ⟨b,bne_iff_ne.mpr n⟩,m⟩
  intro r i
  apply (p _).mpr
  intro u b
  have e : ∀ j ∈ u, ∃ a ∈ u, a≠j ∧ a ∈ s := by
    intro j y
    have w : (u.filter fun x => x != j) ∈ tighten F :=
      List.mem_flatMap.mpr ⟨u,b,List.mem_map.mpr ⟨j,y,rfl⟩⟩
    obtain ⟨a,z,m⟩ := r _ w
    obtain ⟨g,v⟩ := List.mem_filter.mp z
    exact ⟨a,g,bne_iff_ne.mp v,m⟩
  by_cases q : i ∈ u
  · obtain ⟨a,z,m⟩ := e _ q
    exact ⟨a,z,mem_erase.mpr m⟩
  obtain ⟨j,y⟩ := List.exists_mem_of_ne_nil _ (h u b)
  obtain ⟨a,z,_,m⟩ := e _ y
  exact ⟨a,z,mem_erase.mpr ⟨fun f => q (f ▸ z),m⟩⟩

theorem simplify_spare (p : ∀ t, P t ↔ Meets t F) (h : ∀ u ∈ F, u≠[])
    (l : Includes (tighten F) C) (r : Includes C (tighten F)) (s : Finset ℕ) :
    Spare P s ↔ Meets s C := by
  rw [spare_clauses p h]
  exact ⟨r.meet,l.meet⟩

def Serves (F C : Tests) := ∀ u ∈ C,
  u.Nodup ∧ (∀ v ∈ F, ∃ i ∈ v, i ∈ u) ∧ Protected F u

instance (F C : Tests) : Decidable (Serves F C) := by unfold Serves Protected; infer_instance

theorem Serves.append (a : Serves F C) (b : Serves F L) : Serves F (C++L) := by
  intro r h
  exact (List.mem_append.mp h).elim (a _) (b _)

structure Matches (P : Finset ℕ → Prop) (F C : Tests) : Prop where
  rule : ∀ s, P s ↔ Meets s F
  split : ∀ {s}, Meets s F → Contained s C
  serves : Serves F C

theorem Matches.chosen (p : Matches P F C) : P s ↔ Contained s C := by
  refine ⟨fun a => p.split ((p.rule s).mp a),?_⟩
  rintro ⟨u,h,b⟩
  apply (p.rule s).mpr
  intro e z
  obtain ⟨x,q,v⟩ := (p.serves _ h).2.1 _ z
  exact ⟨x,q,b x v⟩

theorem Matches.minimal (p : Matches P F C) : Minimal P s ↔ ∃ u ∈ C, s=u.toFinset := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨u,h,w⟩ := p.chosen.mp a
    exact ⟨u,h,(b _ (p.chosen.mpr ⟨_,h,fun _ e => List.mem_toFinset.mpr e⟩)
      (fun _ e => w _ (List.mem_toFinset.mp e))).symm⟩
  rintro ⟨u,h,rfl⟩
  refine ⟨p.chosen.mpr ⟨u,h,fun _ e => List.mem_toFinset.mpr e⟩,?_⟩
  intro t w e
  apply Finset.Subset.antisymm e
  intro x m
  obtain ⟨z,r,q⟩ := (p.serves _ h).2.2 x (List.mem_toFinset.mp m)
  obtain ⟨i,j,k⟩ := (p.rule t).mp w z r
  exact q i j (List.mem_toFinset.mp (e k)) ▸ k

end Books.Sections.Panels

end Hex.Honey

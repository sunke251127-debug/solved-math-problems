import DeckLoss

/-! One unknown wrong reading is equivalent to two known missing positions. The argument uses a hybrid answer vector. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Panels
open World
variable {s t : Finset ℕ} {F C : Tests} {u v : List ℕ} {x : ℕ}

def OneBad (s : Finset ℕ) (f : ℕ → ℕ) (D : World) :=
  ∃ x, ∀ i ∈ s, i≠x → f i=tally D i

def Corrects (s : Finset ℕ) :=
  ∀ ⦃D E : World⦄, Optimal D.A 10 → Optimal E.A 10 →
    ∀ f, OneBad s f D → OneBad s f E → CommonTree D E

theorem repair_iff : Corrects s ↔ Spare (Spare Resolves) s := by
  constructor
  · intro h i j D E d e f
    apply h d e (fun x => if x=i then tally E x else tally D x)
    · exact ⟨i,fun x _ z => if_neg z⟩
    refine ⟨j,fun x m u => ?_⟩
    by_cases y : x=i
    · exact if_pos y
    exact (if_neg y).trans (f x (mem_erase.mpr ⟨u,mem_erase.mpr ⟨y,m⟩⟩))
  rintro v D E d e f ⟨i,y⟩ ⟨j,z⟩
  apply v i j d e
  intro x h
  obtain ⟨a,b⟩ := mem_erase.mp h
  obtain ⟨c,w⟩ := mem_erase.mp b
  exact (y x w c).symm.trans (z x w a)

def alphabet := [2,7,16,20,24,29,33,37,42,46,51,55,59,64,68,72,81]

def letters : Tests := alphabet.map fun x => [x]

theorem all_letters : Meets s letters ↔ alphabet.toFinset ⊆ s := by
  constructor
  · intro p i m
    obtain ⟨j,h,f⟩ := p [i] (List.mem_map.mpr ⟨i,List.mem_toFinset.mp m,rfl⟩)
    exact (List.mem_singleton.mp h) ▸ f
  intro q e b
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp b
  exact ⟨i,by simp,q (List.mem_toFinset.mpr h)⟩

theorem spare_bound {P : Finset ℕ → Prop} {L : Tests} (q : Matches P F C)
    {n : ℕ} (v : ∀ u ∈ C, n≤u.length)
    (a : ∀ u ∈ C, u.length=n → u ∈ L) (b : ∀ u ∈ L, u ∈ C ∧ u.length=n) :
    (P s ∧ s.card≤n) ↔ s.card=n ∧ ∃ u ∈ L, s=u.toFinset := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨u,d,x⟩ := q.chosen.mp w
    have e : u.toFinset ⊆ s := fun i r => x i (List.mem_toFinset.mp r)
    have y := List.toFinset_card_of_nodup (q.serves _ d).1
    have z := card_le_card e
    have g := v u d
    exact ⟨by omega,u,a _ d (by omega),(eq_of_subset_of_card_le e (by omega)).symm⟩
  rintro ⟨k,u,r,rfl⟩
  exact ⟨q.chosen.mpr ⟨_,(b u r).1,fun _ m => List.mem_toFinset.mpr m⟩,k.le⟩

end Books.Sections.Panels

end Hex.Honey

import HarborBanks

/-! Transfer all non-seam contacts at once. Neither bank needs to be a separately optimal drawing. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

def addSize (n : ℕ) (f : ℕ → ℕ) : Test :=
  fun m a => f (m+if a then n else 0)

theorem connected_basin (h : X ⊆ A) (m : x ∈ X) (g : Meets X) (j : p ∉ X) :
    basin A X p=component (A.erase p) x := by
  have s : X ⊆ A.erase p :=
    fun y v => mem_erase.mpr ⟨fun r => j (r ▸ v),h v⟩
  have z : ∀ y ∈ X, component (A.erase p) x=component (A.erase p) y := by
    intro y w
    apply component_eq
    intro P k
    exact fun t => g P (fun i u l a => k i (s u) l (s a)) x m t y w
  ext y
  rw [basin,mem_biUnion]
  exact ⟨fun ⟨t,k,r⟩ => (z t k).symm ▸ r,fun r => ⟨x,m,r⟩⟩

theorem Dock.adjust (b : Dock A B o) (a : Good (A ∪ B)) (h : X ∈ away A o)
    (i : p ∈ spots A X) :
    (basin (A ∪ B) X p).card=(basin A X p).card+
       if o ∈ basin A X p then B.card-1 else 0 := by
  have u := (mem_filter.mp (b.up h)).1
  obtain ⟨⟨x,m⟩,g⟩ := a.connected u
  obtain ⟨s,e⟩ := mem_filter.mp h
  have t := inside s
  obtain ⟨v,k⟩ := mem_inter.mp i
  have j := (in_halo.mp k).2
  rw [a.basin u (by rwa [b.close t e]) m,connected_basin t m g j]
  exact b.left_size (t m) (fun r => j (r ▸ m)) v

theorem Dock.part (b : Dock A B o) (a : Good (A ∪ B)) (f : ℕ → ℕ) :
    (∑ X ∈ away A o, score (A ∪ B) X o (fun n _ => f n))=
      entry A o (addSize (B.card-1) f) := by
  apply sum_congr rfl
  intro X h
  obtain ⟨s,e⟩ := mem_filter.mp h
  rw [score,score,b.close (inside s) e]
  apply sum_congr rfl
  intro p u
  simp only [b.adjust a h u,addSize,decide_eq_true_eq]

theorem Dock.two (b : Dock A B o) (a : Good (A ∪ B)) (f : ℕ → ℕ) :
    entry (A ∪ B) o (fun n _ => f n)=
      entry A o (addSize (B.card-1) f)+entry B o (addSize (A.card-1) f) := by
  obtain ⟨v,w⟩ := b.split a
  rw [entry,v,sum_union w,b.part a]
  rw [union_comm] at a ⊢
  rw [b.swap.part a]

end Harbors

end Hex.Honey

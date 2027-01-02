import DeckBoth

/-! Transfer row lengths to genuine finite collections of different sets, preserving every size frequency. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Panels
open World
variable {s t : Finset ℕ} {F C : Tests} {u v : List ℕ} {x : ℕ}

def label (u : List ℕ) := (u.map fun i => (2:ℕ)^i).sum

def classes (C : Tests) : Finset (Finset ℕ) :=
  (C.map List.toFinset).toFinset

def sizes (C : Tests) (n : ℕ) : ℕ := (C.filter fun u => u.length==n).length

structure Arranged (C : Tests) : Prop where
  simple : ∀ u ∈ C, u.Nodup
  order : (C.map label).IsChain (· < ·)

variable {n : ℕ}

theorem Arranged.different (p : Arranged C) : (C.map List.toFinset).Nodup := by
  have q := p.order.pairwise.nodup
  refine List.Nodup.map_on ?_ (q.of_map _)
  intro u h v g e
  have y : label u=label v := by
    unfold label
    rw [← List.sum_toFinset _ (p.simple u h),← List.sum_toFinset _ (p.simple v g),e]
  exact List.inj_on_of_nodup_map q h g y

theorem mem_classes : s ∈ classes C ↔ ∃ u ∈ C, s=u.toFinset := by
  rw [classes,List.mem_toFinset,List.mem_map]
  simp only [eq_comm]

theorem Arranged.total (p : Arranged C) : (classes C).card=C.length := by
  rw [classes,List.toFinset_card_of_nodup p.different,List.length_map]

theorem Arranged.at_size (p : Arranged C) (n : ℕ) :
    ((classes C).filter (fun s => s.card=n)).card=sizes C n := by
  let g := fun u : List ℕ => u.length==n
  have e : (classes C).filter (fun s => s.card=n)=classes (C.filter g) := by
    ext s
    rw [mem_filter,mem_classes,mem_classes]
    constructor
    · rintro ⟨⟨u,h,rfl⟩,q⟩
      rw [List.toFinset_card_of_nodup (p.simple _ h)] at q
      exact ⟨_,List.mem_filter.mpr ⟨h,beq_iff_eq.mpr q⟩,rfl⟩
    rintro ⟨u,h,rfl⟩
    obtain ⟨a,b⟩ := List.mem_filter.mp h
    exact ⟨⟨_,a,rfl⟩,(List.toFinset_card_of_nodup (p.simple _ a)).trans (beq_iff_eq.mp b)⟩
  have y : ((C.filter g).map List.toFinset).Nodup :=
    (List.Sublist.map _ List.filter_sublist).nodup p.different
  rw [e,classes,List.toFinset_card_of_nodup y,List.length_map]
  rfl

theorem Dual.counted (p : Dual F C) (e : (F.map label).IsChain (· < ·))
    (d : (C.map label).IsChain (· < ·)) :
    Arranged F ∧ Arranged C :=
  ⟨⟨fun _ h => (p.proper _ h).1,e⟩,⟨fun _ h => (p.checked _ h).1,d⟩⟩

theorem Dual.sharp_cases {b : List ℕ} {L : Tests}
    (p : Dual F C) (q : ∀ u ∈ C, (∀ i ∈ u, i ∉ b) → u.length≤n → u ∈ L)
    (x : ∀ u ∈ L, u ∈ C ∧ (∀ i ∈ u, i ∉ b) ∧ u.length=n) : Sharp n b L := by
  intro s
  constructor
  · rintro ⟨r,a,y⟩
    obtain ⟨u,g,w⟩ := p.resolving.mp r
    have z : u.toFinset ⊆ s := fun _ h => w _ (List.mem_toFinset.mp h)
    have k := List.toFinset_card_of_nodup (p.checked _ g).1
    have j := q _ g (fun i h => a i (w i h)) (k ▸ (card_le_card z).trans y)
    have h := k.trans (x _ j).2.2
    exact ⟨le_antisymm y (h ▸ card_le_card z),_,j,
      (eq_of_subset_of_card_le z (y.trans_eq h.symm)).symm⟩
  rintro ⟨j,u,g,rfl⟩
  obtain ⟨d,h,_⟩ := x _ g
  exact ⟨resolves_of_nodup (p.checked _ d).2.1,fun i k => h i (List.mem_toFinset.mp k),j.le⟩

end Books.Sections.Panels

end Hex.Honey

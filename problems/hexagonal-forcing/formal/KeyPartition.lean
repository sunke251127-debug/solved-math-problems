import KeyChunks

/-! Uniqueness of the label of a sublist can be deduced from a
single separation certificate for the entire catalogue. -/
namespace Hex.Honey.Grow
open Finset Angular
variable {α : Type} {f : α → Stock} {L M : List α} {a b : List ℤ} {k : ℕ}
    {X : Stock} {A B : Finset Pt}

theorem Within.change (a : Within X A) (e : Congruent A B) : Within X B := by
  obtain ⟨Y,m,t⟩ := a
  exact ⟨Y,m,t.trans e⟩

theorem IdentifiesList.contains (g : IdentifiesList X a k) (h : Within X A) :
    Angular.key A ∈ a := by
  obtain ⟨Y,m,t⟩ := h
  rw [← g.key,← t.angular,← local_exact (g.valid Y m).2]
  exact List.mem_map_of_mem m

theorem IdentifiesList.optimal (g : IdentifiesList X a k) (h : Within X A) :
    Optimal A k := by
  obtain ⟨Y,m,t⟩ := h
  exact t.convey (g.valid Y m).1

theorem IdentifiesList.size (g : IdentifiesList X a k) : X.length=a.length := by
  rw [← g.key,List.length_map]

structure KeyPartition (f : α → Stock) (L : List α) (a : List ℤ) : Prop where
  member : ∀ i ∈ L, ∀ A, Within (f i) A → Angular.key A ∈ a
  unique : a.Nodup → ∀ i ∈ L, ∀ j ∈ L, ∀ A, Within (f i) A → Within (f j) A → i=j

theorem KeyPartition.one (f : α → Stock) (i : α) (h : IdentifiesList (f i) a k) :
    KeyPartition f [i] a where
  member _ m _ v := h.contains (List.mem_singleton.mp m ▸ v)
  unique _ _ m _ n _ _ _ := (List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm

theorem KeyPartition.add (u : KeyPartition f L a) (v : KeyPartition f M b) :
    KeyPartition f (L++M) (a++b) := by
  constructor
  · intro i m A w
    exact List.mem_append.mpr ((List.mem_append.mp m).imp
      (fun r => u.member i r A w) (fun r => v.member i r A w))
  intro h i m j n A x y
  obtain ⟨l,r,d⟩ := List.nodup_append.mp h
  rcases List.mem_append.mp m with s|s <;> rcases List.mem_append.mp n with t|t
  · exact u.unique l _ s _ t A x y
  · exact (d _ (u.member _ s A x) _ (v.member _ t A y) rfl).elim
  · exact (d _ (u.member _ t A y) _ (v.member _ s A x) rfl).elim
  exact v.unique r _ s _ t A x y

end Hex.Honey.Grow

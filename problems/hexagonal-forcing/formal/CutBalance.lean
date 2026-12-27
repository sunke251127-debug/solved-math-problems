import EdgeWeight

/-! A cut formula for arbitrary integer flows. The two sides include only
regions and terminal blocks, so middle blocks never enter the balance. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
variable (D : World) {k : ℕ} {i j : D.Area} {t : D.Gate} {c : Bool}

def IsCut (i : D.Area) (t : D.Gate) (U : Finset D.Gate) (V : Finset D.Area) :=
  t ∈ U ∧ i ∉ V ∧ ∀ j, ∀ x ∈ D.split.neighbors j, (x ∈ U ↔ j ∈ V ∨ (j=i ∧ x=t))

theorem tree_cut (a : i ∈ D.adjacentAreas t) : ∃ U V, D.IsCut i t U V := by
  obtain ⟨g,p,r⟩ := D.variation (fun b => decide (b=t.val)) i
  let U := univ.filter (fun x : D.Gate => g x.val=true)
  let V := univ.filter (fun j => j ≠ i ∧ ∃ x ∈ D.split.neighbors j, g x.val=true)
  have hit (x : D.Gate) (m : x ∈ D.split.neighbors i) : x ∈ U ↔ x=t := by
    simp [U,p x.val ((D.near i x).mpr m)]
  refine ⟨U,V,(hit t (D.at_area.mp a)).mpr rfl,by simp [V],?_⟩
  intro j x m
  by_cases e : j=i
  · subst j
    simp [hit x m,V]
  have u : x ∈ U ↔ j ∈ V := by
    simp only [U,V,mem_filter,mem_univ,true_and,e,ne_eq,not_false_eq_true]
    exact ⟨fun b => ⟨x,m,b⟩,fun ⟨y,n,b⟩ =>
      (r j e _ ((D.near j x).mpr m) _ ((D.near j y).mpr n)).trans b⟩
  simp [u,e]

theorem balance_sum (U : Finset D.Gate) (W : D.Area → D.Gate → ℤ) :
    (∑ t ∈ U, ∑ i ∈ D.adjacentAreas t, W i t)=
      ∑ i, ∑ t ∈ (D.split.neighbors i ∩ U), W i t := by
  simp only [adjacentAreas,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]

theorem cut_formula {U : Finset D.Gate} {V : Finset D.Area} (a : i ∈ D.adjacentAreas t)
    (cut : D.IsCut i t U V) (W : D.Area → D.Gate → ℤ) :
    W i t=(∑ x ∈ U, ∑ j ∈ D.adjacentAreas x, W j x)-
      ∑ j ∈ V, ∑ x ∈ D.split.neighbors j, W j x := by
  rw [D.balance_sum,eq_sub_iff_add_eq]
  have e (j : D.Area) : D.split.neighbors j ∩ U =
      if j=i then {t} else if j ∈ V then D.split.neighbors j else ∅ := by
    ext x
    by_cases m : x ∈ D.split.neighbors j
    · rw [mem_inter,cut.2.2 _ _ m]
      by_cases n : j=i
      · subst j
        simp [m,cut.2.1]
      by_cases h : j ∈ V <;> simp [h,m,n]
    by_cases n : j=i
    · subst j
      have : x ≠ t := fun h => m (h.symm ▸ D.at_area.mp a)
      simp [m,this]
    by_cases h : j ∈ V <;> simp [h,m,n]
  rw [← add_sum_erase _ _ (mem_univ i),e,if_pos rfl,sum_singleton]
  apply congrArg (W i t + ·)
  have d : V ⊆ univ.erase i := fun j m => mem_erase.mpr
    ⟨fun h => cut.2.1 (h ▸ m),mem_univ _⟩
  refine (sum_congr rfl (fun j m => ?_)).trans (sum_subset d ?_)
  · rw [e,if_neg (mem_erase.mp (d m)).1,if_pos m]
  · intro j m n
    rw [e,if_neg (mem_erase.mp m).1,if_neg n,sum_empty]

theorem balance_unique (X Y : D.Area → D.Gate → ℤ)
    (col : ∀ t, (∑ i ∈ D.adjacentAreas t, X i t)=∑ i ∈ D.adjacentAreas t, Y i t)
    (row : ∀ i, (∑ t ∈ D.split.neighbors i, X i t)=∑ t ∈ D.split.neighbors i, Y i t)
    (a : i ∈ D.adjacentAreas t) : X i t=Y i t := by
  obtain ⟨U,V,cut⟩ := D.tree_cut a
  rw [D.cut_formula a cut X,D.cut_formula a cut Y]
  simp only [col,row]

end Hex.Honey.World

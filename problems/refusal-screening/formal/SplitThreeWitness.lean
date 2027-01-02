import SplitThreeCore

/-! The size of a disjoint witness forces a lower bound on its exterior
part and determines the possible excess over a row's base weight. -/
namespace Screening.Split.Three
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {X Y Z : Finset α} {s : ℕ}

variable {E : Fam α} {T C e : Finset α} {i j k y : α} {m : Finset α → ℕ}

structure Labels (T : Finset α) (i j k : α) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  all : T = {i,j,k}

theorem Labels.left (l : Labels T i j k) : i ∈ T := by simp [l.all]
theorem Labels.mid (l : Labels T i j k) : j ∈ T := by simp [l.all]
theorem Labels.right (l : Labels T i j k) : k ∈ T := by simp [l.all]
theorem Labels.size (l : Labels T i j k) : T.card = 3 := by
  simp [l.all,l.ij,l.ik,l.jk]
theorem Labels.swap (l : Labels T i j k) : Labels T j i k :=
  ⟨l.ij.symm,l.jk,l.ik,by rw [l.all,insert_comm]⟩
theorem Labels.turn (l : Labels T i j k) : Labels T k i j :=
  ⟨l.ik.symm,l.jk.symm,l.ij,by rw [l.all,insert_comm k,pair_comm k j]⟩

theorem forced (h : Meets (E.erase e) C) (edge : ({i,j} : Finset α) ∈ E)
    (no : i ∉ C) (out : i ∉ e ∨ j ∉ e) : j ∈ C := by
  have ne : ({i,j} : Finset α) ≠ e := by
    rintro rfl
    simp at out
  obtain ⟨x,xm,xc⟩ := h _ (mem_erase.mpr ⟨ne,edge⟩)
  simp only [mem_insert,mem_singleton] at xm
  rcases xm with rfl|rfl
  · exact (no xc).elim
  · exact xc

theorem no_other (h : Meets (E.erase e) C) (a : i ∉ C) (b : j ∉ C)
    (out : i ∉ e ∨ j ∉ e) : ({i,j} : Finset α) ∉ E :=
  fun x => b (forced h x a out)

theorem force_row (h : Meets (E.erase e) C) (a : i ∉ C)
    (out : i ∉ e ∨ e ⊆ T) : outsideStar E T i ⊆ C \ T := by
  intro x m
  obtain ⟨u,v⟩ := mem_filter.mp m
  have n := (mem_sdiff.mp u).2
  exact mem_sdiff.mpr ⟨forced h v a (out.imp_right fun w b => n (w b)),n⟩

theorem row_rest (h : Meets (E.erase {i,y}) C) (a : i ∉ C) (it : i ∈ T) :
    (outsideStar E T i).erase y ⊆ C \ T := by
  intro x m
  obtain ⟨ne,u⟩ := mem_erase.mp m
  obtain ⟨w,v⟩ := mem_filter.mp u
  have n := (mem_sdiff.mp w).2
  have out : x ∉ ({i,y} : Finset α) := by simp [ne,show x ≠ i from fun d => n (d ▸ it)]
  exact mem_sdiff.mpr ⟨forced h v a (Or.inr out),n⟩

def Saves (X Y Z : Finset α) (p q r : Prop) (y : α) (v : ℤ) :=
  v ≤ 0 ∨
  (v ≤ 1 ∧ ((¬p ∧ y ∈ rebate X Y) ∨ (¬q ∧ y ∈ rebate X Z) ∨
    (¬p ∧ ¬q ∧ ¬r ∧ y ∈ special X Y Z))) ∨
  (v ≤ 2 ∧ ¬p ∧ ¬q ∧ ¬r ∧ y ∈ rebate X Y ∧ y ∈ rebate X Z)

theorem one_extra (a : y ∈ X) (c : X.erase y ⊆ C) (g : Y ⊆ C)
    (cost : C.card < X.card) (no : y ∉ Y) : y ∈ rebate X Y := by
  have d := card_erase_of_mem a
  have e := eq_of_subset_of_card_le c (by omega)
  have r : Y ⊆ X := Subset.trans g (e ▸ erase_subset _ _ : C ⊆ X)
  rw [rebate,if_pos r]
  exact mem_sdiff.mpr ⟨a,no⟩

theorem both_extra {p q r : Prop} {v : ℤ}
    (a : y ∈ X) (c : X.erase y ⊆ C) (g : Y ⊆ C) (f : Z ⊆ C)
    (ny : y ∉ Y) (nz : y ∉ Z) (np : ¬p) (nq : ¬q) (nr : ¬r)
    (cost : v + C.card ≤ (X.card:ℤ) + 1) :
    Saves X Y Z p q r y v := by
  have w : (X.erase y ∪ ((Y ∪ Z) \ X)) ⊆ C := union_subset c
    (Subset.trans sdiff_subset (union_subset g f))
  have d : Disjoint (X.erase y) ((Y ∪ Z) \ X) := by
    exact disjoint_left.mpr (fun _ h u => (mem_sdiff.mp u).2 (mem_erase.mp h).2)
  have z := card_le_card w
  have b := card_erase_of_mem a
  have i : 0 < X.card := card_pos.mpr ⟨y,a⟩
  rw [card_union_of_disjoint d] at z
  by_cases e : v ≤ 0
  · exact Or.inl e
  by_cases e' : 1 < v
  · exact Or.inr (Or.inr ⟨by omega,np,nq,nr,one_extra a c g (by omega) ny,
      one_extra a c f (by omega) nz⟩)
  refine Or.inr (Or.inl ⟨by omega,?_⟩)
  by_cases j : Y ⊆ X
  · exact Or.inl ⟨np,by rw [rebate,if_pos j]; exact mem_sdiff.mpr ⟨a,ny⟩⟩
  by_cases k : Z ⊆ X
  · exact Or.inr (Or.inl ⟨nq,by rw [rebate,if_pos k]; exact mem_sdiff.mpr ⟨a,nz⟩⟩)
  refine Or.inr (Or.inr ⟨np,nq,nr,?_⟩)
  rw [special,if_pos ⟨j,k,by omega⟩]
  exact mem_sdiff.mpr ⟨a,fun u => (mem_union.mp u).elim ny nz⟩

theorem save_row (l : Labels T i j k) (h : Covered E T m (3+s))
    (a : y ∈ outsideStar E T i) :
    Saves (outsideStar E T i) (outsideStar E T j) (outsideStar E T k)
      ({i,j} ∈ E) ({i,k} ∈ E) ({j,k} ∈ E) y
      ((m {i,y}:ℤ)+(outsideStar E T i).card-((s:ℤ)+2)) := by
  obtain ⟨w,v⟩ := mem_filter.mp a
  have yt := (mem_sdiff.mp w).2
  have out (x : α) (xt : x ∈ T) (ne : i ≠ x) : x ∉ ({i,y} : Finset α) := by
    simp [ne.symm,show x ≠ y from fun d => yt (d ▸ xt)]
  have jo := out _ l.mid l.ij
  have ko := out _ l.right l.ik
  obtain ⟨C,cost,dis,f⟩ := h.tests _ v
  have ni : i ∉ C := disjoint_left.mp dis (by simp)
  have ny : y ∉ C := disjoint_left.mp dis (by simp)
  have rest := row_rest f ni l.left
  have sum := card_sdiff_add_card_inter C T
  have d := card_erase_of_mem a
  have b := card_le_card rest
  by_cases g : j ∈ C
  · have jm : j ∈ C ∩ T := mem_inter.mpr ⟨g,l.mid⟩
    by_cases r : k ∈ C
    · have sub : ({j,k} : Finset α) ⊆ C ∩ T := by
        intro x m'
        simp only [mem_insert,mem_singleton] at m'
        rcases m' with rfl|rfl
        · exact jm
        · exact mem_inter.mpr ⟨r,l.right⟩
      have q := card_le_card sub
      rw [card_pair l.jk] at q
      exact Or.inl (by omega)
    · have q : 0 < (C ∩ T).card := card_pos.mpr ⟨j,jm⟩
      by_cases z : (outsideStar E T i).card ≤ (C \ T).card
      · exact Or.inl (by omega)
      have s' : outsideStar E T k ⊆ C \ T := force_row f r (Or.inl ko)
      exact Or.inr (Or.inl ⟨by omega,Or.inr (Or.inl ⟨no_other f ni r (Or.inr ko),
        one_extra a rest s' (by omega) (fun t => ny (mem_sdiff.mp (s' t)).1)⟩)⟩)
  · have s' : outsideStar E T j ⊆ C \ T := force_row f g (Or.inl jo)
    have np := no_other f ni g (Or.inr jo)
    have nj : y ∉ outsideStar E T j := fun t => ny (mem_sdiff.mp (s' t)).1
    by_cases r : k ∈ C
    · have q : 0 < (C ∩ T).card := card_pos.mpr ⟨k,mem_inter.mpr ⟨r,l.right⟩⟩
      by_cases z : (outsideStar E T i).card ≤ (C \ T).card
      · exact Or.inl (by omega)
      exact Or.inr (Or.inl ⟨by omega,Or.inl ⟨np,one_extra a rest s' (by omega) nj⟩⟩)
    · have u : outsideStar E T k ⊆ C \ T := force_row f r (Or.inl ko)
      exact both_extra a rest s' u nj (fun t => ny (mem_sdiff.mp (u t)).1) np
        (no_other f ni r (Or.inr ko)) (no_other f g r (Or.inl jo)) (by omega)

end Screening.Split.Three

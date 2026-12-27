import Picks

/-! The three connected cores on three cells. They include the
triangular arrangement, so no assumption of a tree is made. -/
namespace Hex.Honey.Grow
open Finset

theorem tripod {A : Finset Pt} (m : Meets A) (s : A.card=3) :
    ∃ x i j, i ≠ j ∧ A={x,x+dir i,x+dir j} := by
  obtain ⟨a,b⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨x,h,y,t,u,v⟩ := extend_core m (singleton_nonempty a) (singleton_subset_iff.mpr b)
    (by intro r;rw [← r,card_singleton] at s;contradiction)
  have e := mem_singleton.mp h
  subst a
  have n : y ≠ x := by simpa using u
  have w : ({y,x} : Finset Pt).card=2 := by simp [n]
  obtain ⟨z,p,d,l,r,f⟩ := extend_core m (insert_nonempty ..)
    (insert_subset t (singleton_subset_iff.mpr b)) (by intro e;rw [e,s] at w;contradiction)
  have c : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Adj X Y → Adj X d → Y ≠ d →
      X ≠ d → ∃ x i j, i ≠ j ∧ A={x,x+dir i,x+dir j} := by
    rintro X g Y k n ⟨i,rfl⟩ ⟨j,rfl⟩ a e
    refine ⟨X,i,j,fun y => a (congrArg (fun t => X+dir t) y),?_⟩
    refine (eq_of_subset_of_card_le (insert_subset g (insert_subset k (singleton_subset_iff.mpr l))) ?_).symm
    simp [s,n,a,e]
  simp only [mem_insert,mem_singleton,not_or] at p r
  rcases p with rfl|rfl
  · exact c _ t _ b n v.symm f (Ne.symm r.2) (Ne.symm r.1)
  exact c _ b _ t n.symm v f (Ne.symm r.1) (Ne.symm r.2)

def triple (j : Fin 3) : List Pt :=
  if j=0 then [(0,0),(0,1),(0,2)]
  else if j=1 then [(0,0),(0,1),(1,-1)] else [(0,0),(0,1),(1,0)]

def anchor3 (j : Fin 3) (d : I) : Pt := if j=0 then -Chart.rot d (0,1) else 0

set_option maxHeartbeats 3000000 in
theorem turns3 : ∀ i j : I, i ≠ j → ∃ v : Fin 3, ∃ d : I,
    (triple v).toFinset.image (fun u => anchor3 v d+Chart.rot d u)={0,dir i,dir j} := by
  decide +kernel

theorem three_core {A : Finset Pt} (m : Meets A) (s : A.card=3) :
    ∃ v : Fin 3, ∃ b, ∃ F : Chart b, A=(triple v).toFinset.image F.f := by
  obtain ⟨x,i,j,e,h⟩ := tripod m s
  obtain ⟨v,d,w⟩ := turns3 i j e
  let F := Chart.base (c:= !tint d) (x+anchor3 v d) d (by simp)
  refine ⟨v,_,F,?_⟩
  have z : F.f=(fun y => x+y) ∘ fun u => anchor3 v d+Chart.rot d u := by
    funext t
    exact add_assoc _ _ _
  rw [z,← image_image,w,image_insert,image_insert,image_singleton,add_zero,h]

end Hex.Honey.Grow

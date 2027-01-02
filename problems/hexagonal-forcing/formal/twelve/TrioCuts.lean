import ShoreBuild

/-! Three intrinsic sides recover their cap-body pairs without choosing an order. This determines the remaining centre and the set of its openings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores

variable {A B C S T U X Y Z I J K L M N : Finset Pt} {d e : ℕ} {c : Bool}

structure Triad (d e : ℕ) (A B S T U X Y Z : Finset Pt) : Prop where
  one : Ray A S X
  twoRay : Ray A T Y
  three : Ray A U Z
  core : A \ (X ∪ Y ∪ Z)=B
  found : two A d e={S ∪ X,T ∪ Y,U ∪ Z}

theorem Triad.map (a : Triad d e A B S T U X Y Z) (F : Chart c) :
    Triad d e (A.image F.f) (B.image F.f) (S.image F.f) (T.image F.f) (U.image F.f)
      (X.image F.f) (Y.image F.f) (Z.image F.f) := by
  refine ⟨a.one.map F,a.twoRay.map F,a.three.map F,?_,?_⟩
  · rw [← image_union,← image_union,← image_sdiff _ _ F.inj,a.core]
  rw [two,read_move,read_move,← image_union,← two,a.found]
  simp only [image_insert,image_singleton,image_union]

def bundles (S T U X Y Z : Finset Pt) := ({(S,X),(T,Y),(U,Z)} : Finset (Finset Pt × Finset Pt))

theorem Triad.included (a : Triad d e A B S T U X Y Z) (b : Triad d e A C I J K L M N) :
    bundles S T U X Y Z ⊆ bundles I J K L M N := by
  have step (P Q : Finset Pt) (r : Ray A P Q)
      (m : P ∪ Q ∈ ({S ∪ X,T ∪ Y,U ∪ Z} : Finset (Finset Pt))) :
      (P,Q) ∈ bundles I J K L M N := by
    rw [← a.found,b.found] at m
    simp only [mem_insert,mem_singleton] at m
    simp only [bundles,mem_insert,mem_singleton,Prod.mk.injEq]
    exact m.imp (r.equal b.one) (Or.imp (r.equal b.twoRay) (r.equal b.three))
  intro w h
  simp only [bundles,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact step _ _ a.one (by simp)
  · exact step _ _ a.twoRay (by simp)
  exact step _ _ a.three (by simp)

theorem Triad.fit (a : Triad d e A B S T U X Y Z) (b : Triad d e A C I J K L M N) :
    B=C ∧ ({S,T,U} : Finset (Finset Pt))={I,J,K} := by
  have h := Subset.antisymm (a.included b) (b.included a)
  have u := congrArg (fun v : Finset (Finset Pt × Finset Pt) => v.biUnion Prod.snd) h
  have v := congrArg (fun w : Finset (Finset Pt × Finset Pt) => w.image Prod.fst) h
  have collect (s t r x y z : Finset Pt) :
      (bundles s t r x y z).biUnion Prod.snd = x ∪ y ∪ z := by
    ext p
    simp [bundles]
  simp only [collect] at u
  simp only [bundles,image_insert,image_singleton] at v
  exact ⟨by rw [← a.core,← b.core,u],v⟩

theorem Triad.same (a : Triad d e A B S T U X Y Z) (b : Triad d e A C S T U L M N)
    (st : S≠T) (su : S≠U) (tu : T≠U) : X=L ∧ Y=M ∧ Z=N := by
  have h := a.included b
  have x := h (show (S,X) ∈ bundles S T U X Y Z by simp [bundles])
  have y := h (show (T,Y) ∈ bundles S T U X Y Z by simp [bundles])
  have z := h (show (U,Z) ∈ bundles S T U X Y Z by simp [bundles])
  simp only [bundles,mem_insert,mem_singleton,Prod.mk.injEq,st,su,tu,st.symm,su.symm,tu.symm,
    false_and,true_and,or_false,false_or] at x y z
  exact ⟨x,y,z⟩

end Shores
end Hex.Honey

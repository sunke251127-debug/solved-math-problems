import RootPrices
import SparseRows
import TreeMarks
import OneRoot

/-! Corner weights. Odd incoming branches are located at the
zero-weight incidences, independently of all subtree lengths. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i j : D.Area} {t u v : D.Gate}
variable {s : D.Block → Bool} {K W : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → ℕ} {x y : Branch.Vec}
variable {G U R I : Finset D.Gate} {c : ℕ}

noncomputable def factor (i : D.Area) (K : Finset D.Gate) (t : D.Gate) :=
  Branch.face (decide (t ∈ D.zeroPorts i)) (decide (t ∈ K))

noncomputable def corner (i : D.Area) (K : Finset D.Gate) : D.WeightFn :=
  fun s => ∏ t ∈ D.joint i, D.receive t (D.factor i K t) s

noncomputable def cornerSum (i : D.Area) (K : Finset D.Gate) :=
  ∑ s ∈ D.rows i, D.corner i K s

noncomputable def baseline (i : D.Area) (K : Finset D.Gate) :=
  ∏ t ∈ D.joint i, (D.factor i K t).off

theorem zero_sub (i) : D.zeroPorts i ⊆ D.joint i := filter_subset ..

theorem baseline_eq (q : K ⊆ D.joint i) :
    D.baseline i K=baseWeight (D.zeroPorts i).card (K ∩ D.zeroPorts i).card
      (K \ D.zeroPorts i).card := by
  let Z := D.zeroPorts i
  let F := fun t => (D.factor i K t).off
  have l : K \ Z ⊆ D.joint i \ Z := sdiff_subset_sdiff q (Subset.refl _)
  have a : K ∩ Z ⊆ Z := inter_subset_right
  have g : (∏ t ∈ D.joint i \ Z, F t)=14^(K \ Z).card := by
    have e : (∏ t ∈ K \ Z, F t)=14^(K \ Z).card := by
      have h (t) (m : t ∈ K \ Z) : F t=14 := by
        obtain ⟨b,d⟩ := mem_sdiff.mp m
        simp only [F,factor,show t ∉ D.zeroPorts i from d,b,decide_true,decide_false]
        rfl
      rw [prod_congr rfl h,prod_const]
    rw [← e]
    symm
    apply prod_subset l
    intro t m n
    have b : t ∉ K := fun x => n (mem_sdiff.mpr ⟨x,(mem_sdiff.mp m).2⟩)
    have d : t ∉ D.zeroPorts i := (mem_sdiff.mp m).2
    simp only [F,factor,d,b,decide_false]
    rfl
  have h (t) (m : t ∈ Z \ (K ∩ Z)) : F t=56 := by
    have d : t ∈ D.zeroPorts i := (mem_sdiff.mp m).1
    have b : t ∉ K := fun x => (mem_sdiff.mp m).2 (mem_inter.mpr ⟨x,d⟩)
    simp only [F,factor,d,b,decide_false,decide_true]
    rfl
  have f (t) (m : t ∈ K ∩ Z) : F t=696 := by
    have d : t ∈ D.zeroPorts i := (mem_inter.mp m).2
    simp only [F,factor,d,(mem_inter.mp m).1,decide_true]
    rfl
  change (∏ t ∈ D.joint i, F t)=_
  rw [← prod_sdiff (D.zero_sub i),g,← prod_sdiff a,prod_congr rfl h,prod_congr rfl f,
    prod_const,prod_const,card_sdiff_of_subset a,mul_comm]
  rfl

theorem no_odd (q : K ⊆ D.joint i) (g : D.zeroPorts i=∅) :
    D.cornerSum i K=D.income (D.rows i) K := by
  apply sum_congr rfl
  intro s _
  unfold corner lowWeight
  symm
  refine (prod_congr rfl (g:=fun t => D.receive t (D.factor i K t) s) ?_).trans (prod_subset q ?_)
  · intro t m
    simp only [factor,g,notMem_empty,decide_false,m,decide_true]
    rfl
  intro t _ n
  simp [receive,factor,g,n,Branch.face,Z,X,e,Vec.get]

theorem only_odd (q : K ⊆ D.zeroPorts i) (s) :
    D.corner i K s=∏ t ∈ D.zeroPorts i, D.receive t (Branch.face true (decide (t ∈ K))) s := by
  unfold corner
  symm
  refine (prod_congr rfl (g:=fun t => D.receive t (D.factor i K t) s) ?_).trans
    (prod_subset (D.zero_sub i) ?_)
  · intro t m
    simp only [factor,m,decide_true]
  intro t _ n
  simp [receive,factor,n,mt (@q t) n,Branch.face,Z,X,e,Vec.get]

end Hex.Honey.World

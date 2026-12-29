import ReservePrice
import RootMix

/-! A lower bound using just the rows off at all the discounted
positions. Unity factors do not constrain the counted set. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


noncomputable def faceWeight (Z K W : Finset D.Gate) : D.WeightFn :=
  fun s => ∏ u ∈ W, D.receive u
    (Branch.face (decide (u ∈ Z)) (decide (u ∈ K))) s

theorem face_constant {Z : Finset D.Gate} (z : Z ⊆ W) (h : K ⊆ W)
    (m : s ∈ D.reserve i ((K \ Z) ∪ Z)) :
    D.faceWeight Z K W s=baseWeight Z.card (K ∩ Z).card (K \ Z).card := by
  let F := fun u => D.receive u (Branch.face (decide (u ∈ Z)) (decide (u ∈ K))) s
  have q : K \ Z ⊆ W \ Z := sdiff_subset_sdiff h (Subset.refl _)
  have a : K ∩ Z ⊆ Z := inter_subset_right
  have g : (∏ u ∈ W \ Z, F u)=14^(K \ Z).card := by
    have e : (∏ u ∈ K \ Z, F u)=14^(K \ Z).card := by
      have l (t) (b : t ∈ K \ Z) : F t=14 := by
        obtain ⟨c,d⟩ := mem_sdiff.mp b
        simp only [F,receive,d,c,decide_true,decide_false,
          D.when_cold.mpr ((mem_filter.mp m).2 t (mem_union_left _ b))]
        rfl
      rw [prod_congr rfl l,prod_const]
    rw [← e]
    symm
    apply prod_subset q
    intro t p b
    have l : t ∉ K := fun x => b (mem_sdiff.mpr ⟨x,(mem_sdiff.mp p).2⟩)
    have j : t ∉ Z := (mem_sdiff.mp p).2
    simp [F,receive,l,j,Branch.face,Branch.Z,X,Branch.e,Vec.get]
  have l (u) (b : u ∈ Z \ (K ∩ Z)) : F u=56 := by
    have j : u ∈ Z := (mem_sdiff.mp b).1
    have y : u ∉ K := fun x => (mem_sdiff.mp b).2 (mem_inter.mpr ⟨x,j⟩)
    simp only [F,receive,j,y,decide_false,decide_true,
      D.when_cold.mpr ((mem_filter.mp m).2 u (mem_union_right _ j))]
    rfl
  have f (u) (b : u ∈ K ∩ Z) : F u=696 := by
    obtain ⟨c,j⟩ := mem_inter.mp b
    simp only [F,receive,j,c,decide_true,
      D.when_cold.mpr ((mem_filter.mp m).2 u (mem_union_right _ j))]
    rfl
  change (∏ u ∈ W, F u)=_
  rw [← prod_sdiff z,g,← prod_sdiff a,prod_congr rfl l,prod_congr rfl f,
    prod_const,prod_const,card_sdiff_of_subset a,mul_comm]
  rfl

theorem face_sum {f : ℕ → ℕ} {Z : Finset D.Gate} (law : D.ReserveLaw i f)
    (z : Z ⊆ W) (h : K ⊆ W) (u : W ⊆ D.joint i) :
    f ((K \ Z).card+Z.card)*baseWeight Z.card (K ∩ Z).card (K \ Z).card ≤
      ∑ s ∈ D.rows i, D.faceWeight Z K W s := by
  have b : (K \ Z) ∪ Z ⊆ W := union_subset (sdiff_subset.trans h) z
  have n := law _ (b.trans u)
  rw [card_union_of_disjoint sdiff_disjoint] at n
  have y := sum_le_sum_of_subset (f:=D.faceWeight Z K W)
    (show D.reserve i ((K \ Z) ∪ Z) ⊆ D.rows i from filter_subset ..)
  rw [sum_congr rfl (fun _ m => D.face_constant z h m),sum_const,nsmul_eq_mul,
      Nat.cast_id] at y
  exact (Nat.mul_le_mul_right _ n).trans y

theorem face_off {f : ℕ → ℕ} {Z : Finset D.Gate} (law : D.ReserveLaw i f)
    (z : Z ⊆ W) (h : K ⊆ W) (u : W ⊆ D.joint i) (p : t ∈ D.joint i) (r : t ∉ W) :
    f ((K \ Z).card+Z.card+1)*baseWeight Z.card (K ∩ Z).card (K \ Z).card ≤
      (D.reply i t (D.faceWeight Z K W)).off := by
  let U := (K \ Z) ∪ Z
  have b : U ⊆ W := union_subset (sdiff_subset.trans h) z
  have n := law _ (insert_subset p (b.trans u))
  rw [card_insert_of_notMem (show t ∉ U from fun y => r (b y)),
    show U.card=(K \ Z).card+Z.card from card_union_of_disjoint sdiff_disjoint] at n
  have v : D.reserve i (insert t U) ⊆ D.rows i \ D.hot i t := by
    intro s m
    obtain ⟨a,c⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨a,fun d => c t (mem_insert_self ..) (mem_filter.mp d).2⟩
  have y := sum_le_sum_of_subset (f:=D.faceWeight Z K W) v
  rw [sum_congr rfl (fun _ m => D.face_constant z h (D.reserve_anti i
      (subset_insert t U) m)),sum_const,nsmul_eq_mul,Nat.cast_id] at y
  rw [reply,D.yield_cold]
  exact (Nat.mul_le_mul_right _ n).trans y

end Hex.Honey.World

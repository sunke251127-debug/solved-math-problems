import LeafSum
import VectorBound
import MenuTypes

/-! The low endpoint has weights 14 and 3. Each extra active coordinate
thus discounts a row by 11 times its previous weight. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
variable (D : World) {i : D.Area} {t u v w : D.Gate}
variable {s : D.Block → Bool} {K R : Finset D.Gate}

noncomputable def lowWeight (K : Finset D.Gate) : D.WeightFn :=
  fun s => ∏ t ∈ K, (Branch.E e).get (D.activeAt t s)

noncomputable def income (S : Finset (D.Block → Bool)) (K : Finset D.Gate) :=
  ∑ s ∈ S, D.lowWeight K s

noncomputable def reply (i : D.Area) (t : D.Gate) (q : D.WeightFn) : Vec :=
  ⟨D.yieldAt i t q false,D.yieldAt i t q true⟩

theorem reply_get (i : D.Area) (t : D.Gate) (q : D.WeightFn) (b) :
    (D.reply i t q).get b=D.yieldAt i t q b := by cases b <;> rfl

theorem reply_sum (i : D.Area) (t : D.Gate) (q : D.WeightFn) :
    (D.reply i t q).sum=∑ s ∈ D.rows i, q s := D.yield_sum i t q

theorem reply_ends (i : D.Area) (t : D.Gate) (K : Finset D.Gate) :
    (D.reply i t (D.lowWeight K)).sum=D.income (D.rows i) K ∧
    (D.reply i t (D.lowWeight K)).on=D.income (D.hot i t) K :=
  ⟨D.reply_sum ..,D.yield_hot ..⟩

theorem low_step (h : t ∉ K) (s) : D.lowWeight (insert t K) s=
    (if D.lit t s then 3 else 14)*D.lowWeight K s := by
  simp only [lowWeight,prod_insert h,Vec.get,D.when_active,Branch.E,e]

theorem low_cold (n : ∀ t ∈ K, ¬ D.lit t s) : D.lowWeight K s=14^K.card := by
  unfold lowWeight
  rw [prod_congr rfl (g:=fun _ => 14) (fun t m => by rw [D.when_cold.mpr (n t m)];rfl),prod_const]

theorem low_max (K : Finset D.Gate) (s) : D.lowWeight K s ≤ 14^K.card := by
  induction K using Finset.induction_on with
  | empty => simp [lowWeight]
  | @insert t K n ih =>
    rw [D.low_step n,card_insert_of_notMem n,pow_succ]
    split <;> omega

theorem income_max (S : Finset (D.Block → Bool)) (K : Finset D.Gate) :
    D.income S K ≤ S.card*14^K.card := by
  have l := sum_le_sum (s:=S) (fun s _ => D.low_max K s)
  simpa only [income,sum_const,nsmul_eq_mul,Nat.cast_id] using l

theorem cash (S : Finset (D.Block → Bool)) : D.income S ∅=S.card := by
  simp [income,lowWeight]

theorem rebate {S : Finset (D.Block → Bool)} (a : S ⊆ D.rows i) (n : t ∉ K) :
    D.income S (insert t K)+11*D.income (S ∩ D.hot i t) K=14*D.income S K := by
  have e : S ∩ D.hot i t=S.filter (D.lit t) := by
    ext s
    rw [hot,mem_inter,mem_filter,mem_filter]
    exact ⟨fun x => ⟨x.1,x.2.2⟩,fun x => ⟨x.1,a x.1,x.2⟩⟩
  rw [e,income,income,income,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [D.low_step n]
  split <;> omega

theorem rebate_one {S : Finset (D.Block → Bool)} (a : S ⊆ D.rows i) (t : D.Gate) :
    D.income S {t}+11*(S ∩ D.hot i t).card=14*S.card := by
  have h := D.rebate a (notMem_empty t)
  rw [D.cash,D.cash] at h
  exact h

theorem rebate_full (i) (n : t ∉ K) :
    D.income (D.rows i) (insert t K)+11*D.income (D.hot i t) K=14*D.income (D.rows i) K := by
  have h := D.rebate (i:=i) (Subset.refl _) n
  rwa [inter_eq_right.mpr (show D.hot i t ⊆ D.rows i from filter_subset ..)] at h

theorem cash_one (i) (t) :
    D.income (D.rows i) {t}+11*(D.hot i t).card=14*(D.rows i).card := by
  have z := D.rebate_full i (notMem_empty t)
  rw [D.cash,D.cash] at z
  exact z

theorem cash_two (i) (n : u ≠ v) :
    D.income (D.rows i) {u,v}+154*((D.hot i u).card+(D.hot i v).card)=
      196*(D.rows i).card+121*(D.hot i u ∩ D.hot i v).card := by
  have g : u ∉ ({v} : Finset D.Gate) := by simp [n]
  have := D.rebate_full i g
  have := D.cash_one i v
  have := D.rebate_one (i:=i) (show D.hot i u ⊆ D.rows i from filter_subset ..) v
  omega

end Hex.Honey.World

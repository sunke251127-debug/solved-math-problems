import SplitOrder

/-! Deleting irrelevant points preserves every relative order used in
the first-edge experiment. While R is nonempty this deletion only
removes full-rate points. -/
namespace Screening.Split.Ordering
open Finset Screening.Hits Screening.Pairs Screening.Plane
variable {α : Type} [LinearOrder α] {S T R A B W : Finset α} {x y a v j : α}

def Same (A : Finset α) (o p : α → ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, o x < o y ↔ p x < p y

def Local (A : Finset α) (f : Reading α) : Prop :=
  ∀ o p, Same A o p → f o = f p

theorem skipped {f : Reading α} (h : Local A f) (n : x ∉ A) :
    (fun o => f (front x o)) = f := by
  funext o
  apply h
  intro y ym z zm
  simp [front,show y≠x from fun e => n (e ▸ ym),show z≠x from fun e => n (e ▸ zm)]

theorem after {f : Reading α} (h : Local A f) (x : α) :
    Local (A.erase x) (fun o => f (front x o)) := by
  intro o p eq
  apply h
  intro y ym z zm
  by_cases a : y=x
  · subst y; by_cases b : z=x <;> simp [front,b]
  by_cases b : z=x
  · subst z; simp [front,a]
  simpa [front,a,b] using eq y (mem_erase.mpr ⟨a,ym⟩) z (mem_erase.mpr ⟨b,zm⟩)

theorem retain_step (ra : R ⊆ A) (x : α) : step R x ⊆ A.erase x := by
  unfold step
  split
  · exact empty_subset _
  · rename_i nx
    exact fun y ym => mem_erase.mpr ⟨fun e => nx (e ▸ ym),ra ym⟩

theorem project (ra : R ⊆ A) (inc : A ⊆ S) {f : Reading α} (locality : Local A f) :
    avg R S f = avg R A f := by
  induction S using Finset.strongInductionOn generalizing R A f with
  | _ S ih =>
    rcases A.eq_empty_or_nonempty with a|a
    · have c : f = fun _ => f (fun _ => 0) := by
        funext o
        exact locality o _ (by simp [Same,a])
      rw [c,constant,constant]
    have q := a.mono inc
    apply mul_left_cancel₀ (size_pos R q).ne'
    rw [average _ _ q,← sum_sdiff inc]
    have u : (∑ x ∈ S \ A, rate R x * avg (step R x) (S.erase x)
        (fun o => f (front x o))) = size R (S \ A) * avg R A f := by
      unfold size
      rw [sum_mul]
      refine sum_congr rfl fun x m => ?_
      obtain ⟨p,n⟩ := mem_sdiff.mp m
      have no : x ∉ R := fun t => n (ra t)
      have z : A ⊆ S.erase x :=
        fun y ym => mem_erase.mpr ⟨fun e => n (e ▸ ym),inc ym⟩
      rw [step,if_neg no,skipped locality n,ih _ (erase_ssubset p) ra z locality]
    have v : (∑ x ∈ A, rate R x * avg (step R x) (S.erase x)
        (fun o => f (front x o))) = size R A * avg R A f := by
      rw [average _ _ a]
      refine sum_congr rfl fun x m => ?_
      rw [ih _ (erase_ssubset (inc m)) (retain_step ra x) (erase_subset_erase x inc)
        (after locality x)]
    have add : size R (S \ A) + size R A = size R S := sum_sdiff inc
    rw [u,v,← add_mul,add]

end Screening.Split.Ordering

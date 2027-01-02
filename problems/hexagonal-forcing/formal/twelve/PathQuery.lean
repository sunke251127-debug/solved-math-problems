import CutTests

/-! Adaptive identification of the 32 weighted trees. An arbitrary dependent continuation is allowed after each observed count. Costs count queries, not the preprocessing of the drawing. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

abbrev Signal := ℕ → ℕ
abbrev Survey := ℕ → Signal

inductive Plan where
  | finish (i : ℕ)
  | ask (m : ℕ) (next : ℕ → Plan)

namespace Plan

def run : Plan → Signal → ℕ × ℕ
  | finish i, _ => (i,0)
  | ask m f, a => let z := run (f (a m)) a; (z.1,z.2+1)

def first : Plan → Option ℕ
  | finish _ => none
  | ask m _ => some m

def Correct (t : Plan) (a : Survey) (S : Finset ℕ) :=
  ∀ i ∈ S, (t.run (a i)).1=i

def Bounded (t : Plan) (a : Survey) (S : Finset ℕ) (h : ℕ) :=
  ∀ i ∈ S, (t.run (a i)).2≤h

def cost (t : Plan) (a : Survey) (S : Finset ℕ) := ∑ i ∈ S, (t.run (a i)).2

instance (t : Plan) (a : Survey) (S : Finset ℕ) : Decidable (t.Correct a S) := by
  unfold Correct
  infer_instance

instance (t : Plan) (a : Survey) (S : Finset ℕ) (h : ℕ) : Decidable (t.Bounded a S h) := by
  unfold Bounded
  infer_instance

variable {a : Survey} {f : ℕ → Plan} {S T : Finset ℕ} {h : ℕ}

theorem budget (t : Plan) : t.Bounded a S (t.cost a S) := by
  intro i p
  exact single_le_sum (f:=fun j => (t.run (a j)).2) (fun _ _ => Nat.zero_le _) p

theorem stop (c : (finish i).Correct a S) : S.card≤1 := by
  have r : S ⊆ {i} := fun j p => mem_singleton.mpr
    (show i=j from by simpa [run] using c j p).symm
  exact (card_le_card r).trans (by simp)

theorem positive (b : (ask m f).Bounded a S h) (w : S.Nonempty) : 1≤h := by
  obtain ⟨i,q⟩ := w
  have u := b i q
  simp only [run] at u
  omega

def same (a : Survey) (S : Finset ℕ) (m v : ℕ) := S.filter (fun i => a i m=v)

theorem step (c : (ask m f).Correct a S) (b : (ask m f).Bounded a S h) (v : ℕ) :
    (f v).Correct a (same a S m v) ∧ (f v).Bounded a (same a S m v) (h-1) := by
  constructor <;> intro i p <;> obtain ⟨u,l⟩ := mem_filter.mp p
  · simpa only [run,l] using c _ u
  have z := b _ u
  simp only [run,l] at z
  omega

theorem ignored (c : (ask m f).Correct a S) (b : (ask m f).Bounded a S h)
    (p : ∀ i ∈ S, a i m=v) : (f v).Correct a S ∧ (f v).Bounded a S (h-1) ∧
      (ask m f).cost a S=S.card+(f v).cost a S := by
  have g := step c b v
  rw [same,filter_true_of_mem p] at g
  refine ⟨g.1,g.2,?_⟩
  calc
    _ = ∑ i ∈ S, (((f v).run (a i)).2+1) := by
      exact sum_congr rfl (fun i hi => by simp [run,p _ hi])
    _ = _ := by simp [cost,sum_add_distrib,Nat.add_comm]

end Plan

end Books.Sections.Policy

end Hex.Honey

import PathFacts

/-! A decision tree may return a group label. Its charge weights each row by the number of shapes represented. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}

structure Scale where
  label : ℕ → ℕ
  weight : ℕ → ℕ
  starts : List ℕ
  best : ℕ

variable {p : Scale}

def Classifies (p : Scale) (t : Plan) (a : Survey) (S : Finset ℕ) :=
  ∀ i ∈ S, (t.run (a i)).1=p.label i

instance (p : Scale) (t : Plan) (a : Survey) (S : Finset ℕ) :
    Decidable (Classifies p t a S) := by unfold Classifies;infer_instance

def mass (p : Scale) (S : Finset ℕ) := ∑ i ∈ S, p.weight i

def paid (p : Scale) (t : Plan) (a : Survey) (S : Finset ℕ) :=
  ∑ i ∈ S, p.weight i * (t.run (a i)).2

def due (p : Scale) (a : Survey) (f : ℕ → Plan) (S : Finset ℕ) (m v : ℕ) :=
  paid p (f v) a (same a S m v)

theorem branch (c : Classifies p (ask m f) a S) (b : (ask m f).Bounded a S h)
    (v : ℕ) : Classifies p (f v) a (same a S m v) ∧ (f v).Bounded a (same a S m v) (h-1) := by
  constructor <;> intro i y <;> obtain ⟨g,l⟩ := mem_filter.mp y
  · simpa only [run,l] using c _ g
  have z := b _ g
  simp only [run,l] at z
  omega

theorem total (p : Scale) (a : Survey) (f : ℕ → Plan) (S : Finset ℕ) (m : ℕ) :
    paid p (ask m f) a S=mass p S+∑ i ∈ S, p.weight i*((f (a i m)).run (a i)).2 := by
  simp only [paid,run,Nat.mul_succ,sum_add_distrib,mass]
  exact Nat.add_comm _ _

theorem split_paid (p : Scale) (a : Survey) (f : ℕ → Plan) (S : Finset ℕ) (m v : ℕ) :
    mass p S + (due p a f S m v + due p a f S m (v+1) +
      due p a f S m (v+2) + due p a f S m (v+3)) ≤ paid p (ask m f) a S := by
  let c i := p.weight i*((f (a i m)).run (a i)).2
  have eq (j : ℕ) : due p a f S m j=∑ i ∈ S, if a i m=j then c i else 0 := by
    rw [due,paid,same,sum_filter]
    refine sum_congr rfl ?_
    intro i _
    split
    next l => exact congrArg (fun b => p.weight i*((f b).run (a i)).2) l.symm
    rfl
  rw [total,eq,eq,eq,eq,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply Nat.add_le_add_left
  refine sum_le_sum ?_
  intro i _
  unfold c
  split_ifs <;> omega

theorem no_information (c : Classifies p (ask m f) a S) (b : (ask m f).Bounded a S h)
    (z : ∀ i ∈ S, a i m=v) : Classifies p (f v) a S ∧ (f v).Bounded a S (h-1) ∧
      paid p (ask m f) a S=mass p S+paid p (f v) a S := by
  have g := branch c b v
  rw [same,filter_true_of_mem z] at g
  refine ⟨g.1,g.2,?_⟩
  rw [total,paid]
  exact congrArg _ (sum_congr rfl (fun i l => by rw [z i l]))

end Books.Sections.Policy.Pollen
end Hex.Honey

import PollenGoal

/-! The complete depth versus average frontier follows from three explicit policies and a lower table. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}
variable {p : Scale} {C : List Column} {z : Column}

variable {L : List ℕ} {x y z : ℕ}

def Attains (p : Scale) (L : List ℕ) (t : Plan) (h n : ℕ) :=
  Classifies p t (series L) cases32 ∧ t.Bounded (series L) cases32 h ∧ bill p L t=n

instance (p : Scale) (L : List ℕ) (t : Plan) (h n : ℕ) :
    Decidable (Attains p L t h n) := by unfold Attains;infer_instance

def Feasible (p : Scale) (L : List ℕ) (h n : ℕ) :=
  ∃ t, Answers p L t ∧ Wall L t h ∧ bill p L t≤n

theorem Attains.expand (u : Attains p L t d x) (a : d≤h) (b : x≤n) : Feasible p L h n :=
  ⟨t,answers_iff.mpr u.1,fun A g => (time_iff.mp u.2.1 A g).trans a,u.2.2.le.trans b⟩

structure Sharp (p : Scale) (L : List ℕ) (d x y z : ℕ) : Prop where
  exact_cost : ∀ h n, Feasible p L h n ↔ d≤h ∧ quote d x y z h≤n
  first : ∀ t h, Answers p L t → Wall L t h → bill p L t=quote d x y z h →
    t.first=some p.best
  start : ∀ t, Answers p L t → Wall L t d → ∃ m ∈ p.starts, t.first=some m

theorem sharp {t₀ t₁ t₂ : Plan} (l : Limit p L d x y z)
    (u : Attains p L t₀ d x) (v : Attains p L t₁ (d+1) y) (w : Attains p L t₂ (d+2) z) :
    Sharp p L d x y z := by
  refine ⟨?_,fun t h a b => (l _ _ a b).2.2.2,fun t a b => (l _ _ a b).2.2.1 rfl⟩
  intro h n
  constructor
  · rintro ⟨t,a,b,c⟩
    obtain ⟨r,s,_⟩ := l t h a b
    exact ⟨r,s.trans c⟩
  rintro ⟨r,s⟩
  unfold quote at s
  split at s
  · exact u.expand r s
  split at s
  · exact v.expand (by omega) s
  exact w.expand (by omega) s

theorem always (L : List ℕ) (t : Plan) :
    ∃ h, Wall L t h := ⟨t.cost (series L) cases32,time_iff.mp (budget t)⟩

end Books.Sections.Policy.Pollen
end Hex.Honey

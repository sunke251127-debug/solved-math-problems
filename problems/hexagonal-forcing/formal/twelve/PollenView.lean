import PollenHidden
import PollenTarget

/-! Certify every starting probe, and interpret all time budgets by a sum over arbitrary geometric representatives. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Sections.Policy.Pollen
open Plan
variable {a : Survey} {i j k v n d m s h e u q : ℕ} {f : ℕ → Plan} {S : Finset ℕ} {t : Plan}

open Grow Grow.Saddle.Gauge
variable {L : List ℕ} {p : Scale} {x y z : ℕ}

def Seats (p : Scale) (L : List ℕ) (d : ℕ) (ts : List Plan) :=
  ts.map Plan.first=p.starts.map some ∧
  ∀ t ∈ ts, Classifies p t (series L) cases32 ∧ t.Bounded (series L) cases32 d

instance (p : Scale) (L : List ℕ) (d : ℕ) (ts : List Plan) :
    Decidable (Seats p L d ts) := by unfold Seats;infer_instance

def Launch (p : Scale) (L : List ℕ) (d : ℕ) :=
  ∀ m ∈ p.starts, ∃ t : Plan, t.first=some m ∧ Answers p L t ∧ Wall L t d

theorem Seats.launch {ts : List Plan} (u : Seats p L d ts) : Launch p L d := by
  intro m b
  have w : some m ∈ ts.map Plan.first := by
    rw [u.1]
    exact List.mem_map.mpr ⟨m,b,rfl⟩
  obtain ⟨t,g,v⟩ := List.mem_map.mp w
  obtain ⟨c,e⟩ := u.2 t g
  exact ⟨t,v,answers_iff.mpr c,time_iff.mp e⟩

theorem Sharp.starters (a : Sharp p L d x y z) (b : Launch p L d) (m : ℕ) :
    m ∈ p.starts ↔ ∃ t : Plan, t.first=some m ∧ Answers p L t ∧ Wall L t d := by
  refine ⟨b m,?_⟩
  rintro ⟨t,f,c,u⟩
  obtain ⟨j,v,h⟩ := a.start t c u
  exact (Option.some.inj (h.symm.trans f)) ▸ v

noncomputable def allTimes (r : Fin n → Finset Pt) (L : List ℕ) (t : Plan) :=
  ∑ l : Fin n, (t.run (readout L (r l))).2

structure Window (r : Fin n → Finset Pt) (Q : Plan → Prop) (L : List ℕ)
    (d x y z : ℕ) (starts : List ℕ) (first : ℕ) : Prop where
  costs : ∀ h u, (∃ t, Q t ∧ Wall L t h ∧ allTimes r L t≤u) ↔ d≤h ∧ quote d x y z h≤u
  optimum : ∀ t h, Q t → Wall L t h → allTimes r L t=quote d x y z h →
    t.first=some first
  initial : ∀ m, m ∈ starts ↔ ∃ t : Plan, t.first=some m ∧ Q t ∧ Wall L t d
  free : ∀ t, Q t → z≤allTimes r L t ∧ (allTimes r L t=z → t.first=some first)

theorem Sharp.window {r : Fin n → Finset Pt} {Q : Plan → Prop}
    (a : Sharp p L d x y z) (b : Launch p L d) (u : Tallies) (v : p.weight=shapes)
    (q : ∀ t, Answers p L t ↔ Q t)
    (g : Represents (fun A => Optimal A 10) r) :
    Window r Q L d x y z p.starts p.best := by
  have e (t : Plan) : allTimes r L t=bill p L t := (weighted u v g t L).symm
  constructor
  · intro h m
    simp only [e,← q]
    exact a.exact_cost h m
  · intro t h c w
    rw [e]
    exact a.first _ _ ((q _).mpr c) w
  · intro m
    simp only [← q]
    exact a.starters b m
  · intro t c
    rw [e]
    exact a.lower_unrestricted _ ((q t).mpr c)

end Books.Sections.Policy.Pollen
end Hex.Honey

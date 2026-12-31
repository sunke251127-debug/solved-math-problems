import PathStart
import PathFacts

/-! A lower bound with more measurements available is also valid with fewer. The plan stores only the next question as a function of the previous answer. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

variable {a : Survey} {L U R : List ℕ} {q : ℕ} {t : Plan}

def Plan.hide (L : List ℕ) : Plan → Plan
  | finish i => finish i
  | ask m f => ask m (fun v => (f (if m ∈ L then 0 else v)).hide L)

theorem Plan.first_hide (t : Plan) : (t.hide L).first=t.first := by
  cases t <;> rfl

theorem Plan.hidden (p : L ⊆ U) (t : Plan) (i : ℕ) :
    (t.hide U).run (series L i)=t.run (series U i) := by
  induction t with
  | finish _ => rfl
  | ask m f ih =>
    have e : (if m ∈ U then 0 else series L i m)=series U i m := by
      by_cases z : m ∈ U
      · simp [z,series]
      have b : m ∉ L := fun w => z (p w)
      simp [z,series,b]
    simp only [hide,run,e,ih]

theorem Guarantee.weaken (g : Guarantee (series L) R 5 q) (p : L ⊆ U) :
    Guarantee (series U) R 5 q := by
  refine ⟨?_⟩
  intro t h c b
  have l : (t.hide U).Correct (series L) cases32 := by
    intro i m
    rw [Plan.hidden p]
    exact c i m
  have y : (t.hide U).Bounded (series L) cases32 h := by
    intro i m
    rw [Plan.hidden p]
    exact b i m
  have w := g.force _ _ l y
  have k : (t.hide U).cost (series L) cases32=t.cost (series U) cases32 :=
    sum_congr rfl (fun i _ => by rw [Plan.hidden p])
  rwa [k,Plan.first_hide] at w

def Achieves (L : List ℕ) (m : ℕ) (t : Plan) :=
  m ∉ L ∧ t.first=some m ∧ t.Correct (series L) cases32 ∧ t.Bounded (series L) cases32 5

instance (L : List ℕ) (m : ℕ) (t : Plan) : Decidable (Achieves L m t) := by
  unfold Achieves
  infer_instance

def Starts (L : List ℕ) (m : ℕ) :=
  m ∉ L ∧ ∃ t, t.first=some m ∧ Identifies L t ∧
    ∀ A, Optimal A 10 → (t.run (readout L A)).2≤5

theorem Achieves.works (p : Achieves L m t) : Starts L m :=
  ⟨p.1,t,p.2.1,identifies_iff.mpr p.2.2.1,time_iff.mp p.2.2.2⟩

theorem Guarantee.only (g : Guarantee (series L) R 5 q) (p : Starts L m) :
    m ∈ R ∧ m ∉ L := by
  obtain ⟨w,t,z,c,b⟩ := p
  obtain ⟨j,h,l⟩ := (g.force t 5 (identifies_iff.mp c) (time_iff.mpr b)).2.2.1 rfl
  have e : m=j := Option.some.inj (z.symm.trans l)
  exact ⟨e.symm ▸ h,w⟩

end Books.Sections.Policy

end Hex.Honey

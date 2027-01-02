import PathBell

/-! The cost penalty at the initial state recovers all optimal first probes. Every tested size, including an unused size, is covered. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Books.Sections.Policy
open World
variable {i j v n d m s : ℕ}

open Plan
variable {a : Survey} {C : List Column} {L : List ℕ} {B : Board}
  {h height price : ℕ} {t : Plan}

structure Guarantee (a : Survey) (L : List ℕ) (height price : ℕ) : Prop where
  force : ∀ (t : Plan) (h : ℕ), t.Correct a cases32 → t.Bounded a cases32 h →
    height ≤ h ∧ price ≤ t.cost a cases32 ∧
      (h=height → ∃ m ∈ L, t.first=some m) ∧
      (t.cost a cases32=price → t.first=some 64)

theorem Guarantee.mean (g : Guarantee a L height price) (c : t.Correct a cases32) :
    price ≤ t.cost a cases32 ∧ (t.cost a cases32=price → t.first=some 64) := by
  have w := g.force t _ c (budget t)
  exact ⟨w.2.1,w.2.2.2⟩

theorem Certificate.guarantee (v : Desks a C) (r : Certificate B C L)
    (s : B 0=⟨4294967295,height,price⟩) : Guarantee a L height price := by
  constructor
  intro t h c b
  cases t with
  | finish i =>
    exact ((show ¬ cases32.card≤1 by decide +kernel) (stop c)).elim
  | ask m f =>
    have e : active (B 0).bits=cases32 := by rw [s];exact universe_active
    rw [← e] at c b
    obtain ⟨u,w⟩ := charge_step v r (fun i => r.lower v (f i)) (i:=0) (by decide) c b
    rw [e,s] at w
    rw [s] at u
    simp only [surcharge,true_and,List.mem_singleton] at w u
    refine ⟨by omega,by omega,?_,?_⟩
    · intro g
      by_cases p : m ∈ L
      · exact ⟨m,p,rfl⟩
      simp [p] at u
      omega
    intro z
    by_cases p : m=64
    · exact congrArg some p
    simp [p] at w
    omega

end Books.Sections.Policy

end Hex.Honey

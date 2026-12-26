import Stretch
import OffsetBound

namespace Hex.Honey
open Finset
open scoped Classical

theorem prescribed_ports (k d : ℕ) (hk : d+2 ≤ k) :
    ∃ D : World, D.A.card=H (k-d)+13*d ∧ forcing D.A=k ∧
      (D.starts true).card=k ∧ (D.starts false).card=k+d ∧ D.centres=0 := by
  obtain ⟨⟨C,M⟩,u,p,_,_,b,a⟩ := Reflect.outgoing_chain (show 2 ≤ k-d by omega) d
  obtain ⟨A,s,y,f⟩ := u
  change C=_ at y
  subst C
  let D : World := ⟨A,M,f,p⟩
  have sz : D.A.card=H (k-d)+13*d := by rw [formula]; exact s
  rw [show k-d+d=k by omega] at b
  rw [show k-d+2*d=k+d by omega] at a
  exact ⟨D,sz,D.cap_exact hk sz b a⟩

theorem World.gap_cost (D : World) (k d : ℕ) (hk : d+2 ≤ k) (u : k ≤ forcing D.A)
    (v : (D.starts true).card+d ≤ (D.starts false).card ∨
      (D.starts false).card+d ≤ (D.starts true).card) :
    H (k-d)+13*d+D.centres ≤ D.A.card := by
  have l := D.firm (witness_iff D.A)
  have a : forcing D.A ≤ (D.starts true).card := D.law.first_bound l
  have b : forcing D.A ≤ (D.starts false).card := D.law.dual.first_bound (lower_dual l)
  apply D.price_interval hk u
  rw [D.gate_card (D.separated (by omega) l) true,Bool.not_true]
  omega

/-- For k≥d+2 the three additional constraints (endpoint count, signed
counts, absolute imbalance) have the same sharp cost in outer cells.
A single example attains all bounds, and it has no enclosed cells. -/
theorem offset_minimum (k d : ℕ) (hk : d+2 ≤ k) :
    (∃ D : World, D.A.card=H (k-d)+13*d ∧ forcing D.A=k ∧
      (D.starts true).card=k ∧ (D.starts false).card=k+d ∧
      Fintype.card D.Gate=2*k+d ∧ D.centres=0) ∧
    ∀ D : World, k ≤ forcing D.A →
      (2*k+d ≤ Fintype.card D.Gate ∨
        (D.starts true).card+d ≤ (D.starts false).card ∨
        (D.starts false).card+d ≤ (D.starts true).card) →
      H (k-d)+13*d+D.centres ≤ D.A.card := by
  constructor
  · obtain ⟨D,p,q,a,b,c⟩ := prescribed_ports k d hk
    refine ⟨D,p,q,a,b,?_,c⟩
    rw [D.gate_card (D.separated (by omega) (D.firm (witness_iff D.A))) true,Bool.not_true,a,b]
    omega
  · rintro D u (v|v)
    · exact D.price_interval hk u v
    · exact D.gap_cost k d hk u v

end Hex.Honey

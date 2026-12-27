import CentralCone

/-! Sharp global result for systems all of whose regions have D=0,
including the two unsettled residues. -/
namespace Hex.Honey.World
open Finset Branch
open scoped Classical
set_option autoImplicit false
variable (D : World) {i j r : D.Area} {t u v : D.Gate} {k n : ℕ}
variable {s g : D.Block → Bool} {K W R G : Finset D.Gate} {S T : Finset D.Area}
variable {d : D.Gate → Mark} {w : Mark} {x y : Vec}
set_option maxHeartbeats 1600000


def BestSite (i : D.Area) :=
  (D.figures i).D=0 ∧
    (if D.gap i≤1 then D.BestLight i else D.Crown i (D.joint i))

theorem flat_mass (C : HeavyTables) (hk : 7≤k) (a : Optimal D.A k)
    (f : ∀ i, (D.figures i).D=0) :
    Attains (maxima D.A).card (2^((k-3)%4)*Charge.total ((k-3)/4))
      (∀ i, D.BestSite i) := by
  have s : 3≤k := by omega
  by_cases g : ∀ i, D.gap i≤1
  · apply (D.distinct_mass hk a g).replace
    simp only [BestSite,f,g,if_true,true_and]
  push Not at g
  obtain ⟨r,m⟩ := g
  have h : 2≤D.gap r := by omega
  have y (i) (n : i≠r) := D.large_fee s a h n
  obtain ⟨d',x,l,e⟩ := D.charge_root (r:=r) s a f y
  have b := D.binary_if_flat s a f
  have v := D.central_node s a h (f r) (fun _ => D.binary_nonneg s a b) (C s a (f r))
  have w : Attains (D.value {r} d') (2^D.fee r*Charge.total ((k-3)/4))
      (D.Crown r (D.joint r)) := D.central_bound v x l
  have u := e.multiply w (by positivity)
  rw [← pow_add,add_comm _ (D.fee r),D.fee_rest s a] at u
  apply u.replace
  simp only [BestSite,f,true_and]
  constructor
  · rintro ⟨z,c⟩ i
    split
    next j => exact z i (fun e => by subst i;omega)
    next j =>
      have p : i=r := by by_contra t;exact j (y i t)
      exact p.symm ▸ c
  intro z
  exact ⟨fun j n => by simpa only [if_pos (y j n)] using z j,by simpa only [if_neg (not_le.mpr m)] using z r⟩

end Hex.Honey.World

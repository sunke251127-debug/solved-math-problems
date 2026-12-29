import SevenDegrees

/-! With index zero at the claimed exceptional vertex, three local tests and two short sums recover the whole row. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Frontier Grow
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

namespace Census16
variable {D : World} {L : List Pt} {R : Matrix m} {f : V → Fin m}

variable {z : Seven ≃ D.Area} {Y : Sheet} {G : Groups m}

def RootHere (G : Groups m) (Y : Sheet) :=
  (portsAt G 0=4 ∧ degree Y 0=4) ∨
  (portsAt G 0=6 ∧ 1 ∈ neighbours Y 0 ∧ 2 ∈ neighbours Y 0 ∧
    portsAt G 1=6 ∧ portsAt G 2=6) ∨ portsAt G 0=8

def leafAt (Y : Sheet) (i : Seven) := i≠0 ∧ degree Y i=1

instance (Y : Sheet) (i : Seven) : Decidable (leafAt Y i) := by
  unfold leafAt
  infer_instance

def reading (G : Groups m) (Y : Sheet) : World.RootData :=
  (portsAt G 0,degree Y 0,
   (ids.map fun i => if leafAt Y i then 1 else 0).sum,
   (ids.map fun i => if leafAt Y i ∧ i ∈ neighbours Y 0 then 1 else 0).sum)

theorem Complete.base (u : Complete z Y) (a : Optimal D.A 16)
    (p : ∀ i, (D.figures (z i)).q=portsAt G i) (h : RootHere G Y) :
    D.gap (z 0)=1 := by
  apply (D.gap_test (n:=3) (by decide) a _).mpr
  rw [World.RootTest,p,u.degree_eq]
  rcases h with h|⟨q,r,s,t,v⟩|h
  · exact .inl h
  · exact .inr (.inl ⟨q,z 1,z 2,z.injective.ne (by decide),
      (u.adjacent ..).mpr r,(u.adjacent ..).mpr s,(p 1).trans t,(p 2).trans v⟩)
  exact .inr (.inr h)

theorem Complete.tip (u : Complete z Y) (s : D.Rooted (z 0)) (i : Seven) :
    z i ∈ D.tipSet (z 0) ↔ leafAt Y i := by
  have b : 1<Fintype.card D.Area := by rw [← Fintype.card_congr z,Fintype.card_fin];decide
  rw [World.tipSet,mem_filter,D.in_sinkSet,u.degree_eq]
  refine ⟨fun h => ⟨fun g => h.1.1 (congrArg z g),h.2⟩,fun h =>
    ⟨⟨z.injective.ne h.1,fun m => ?_⟩,h.2⟩⟩
  obtain ⟨g,t⟩ := s.hub_out b (D.in_hubSet.mpr ⟨z.injective.ne h.1,m⟩)
  have d := (D.joint_degree (z i)).1
  rw [t,card_empty,g,u.degree_eq,h.2] at d
  contradiction

theorem Complete.direct (u : Complete z Y) (s : D.Rooted (z 0)) (i : Seven) :
    z i ∈ D.firstTips (z 0) ↔ leafAt Y i ∧ i ∈ neighbours Y 0 := by
  rw [World.firstTips,mem_inter,← u.tip s,← u.adjacent]
  exact and_congr_right fun w => s.tip_at_root w

theorem size_by_seven (z : Seven ≃ D.Area) (T : Finset D.Area)
    (P : Seven → Prop) [DecidablePred P] (a : ∀ i, z i ∈ T ↔ P i) :
    T.card=(ids.map fun i => if P i then 1 else 0).sum := by
  rw [ids_sum]
  have s := Equiv.sum_comp z (fun x => if x ∈ T then (1:ℕ) else 0)
  simp only [a] at s
  rw [s,← sum_filter,show univ.filter (· ∈ T)=T by ext;simp,sum_const,smul_eq_mul,mul_one]

theorem Complete.read (u : Complete z Y) (s : D.Rooted (z 0))
    (p : ∀ i, (D.figures (z i)).q=portsAt G i) :
    D.rootData (z 0)=reading G Y := by
  rw [World.rootData,reading,p,u.degree_eq,size_by_seven z _ _ (u.tip s),
    size_by_seven z _ _ (u.direct s)]

end Census16

end Hex.Honey

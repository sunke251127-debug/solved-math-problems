import BottomRecover
import AcrossOrders

/-! From one observed count to every admissible reading. The decoder uses natural numbers only. -/
namespace Hex.Honey.Radial
open Finset Charge Grow
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
variable {k n r z : ℕ} {W L : List ℕ} {A B : Finset Pt}

def guess (k z : ℕ) : Finset (List ℕ) :=
  (words ((k-3)/4+1) ((k-3)%4)).filter fun W => series (0:ℕ) W=z

theorem guess_mem : W ∈ guess k z ↔
    W ∈ words ((k-3)/4+1) ((k-3)%4) ∧ readout k W k=z := by
  rw [guess,mem_filter,word_bottom]

theorem reads_eq (u : W ∈ words (n+1) r) (v : L ∈ words (n+1) r) (p : r≤3) :
    readout k W k=readout k L k ↔ readout k W=readout k L := by
  obtain ⟨x,y⟩ := words_iff.mp u
  obtain ⟨l,s⟩ := words_iff.mp v
  rw [Low.bottom_iff k x l (y.le.trans p) (y.trans s.symm),
    spectrum_iff k x l (y.le.trans p) (y.trans s.symm)]

theorem Family.bottom (h : Family k n r) (a : JointOptimal A k) (b : JointOptimal B k) :
    frequency A k=frequency B k ↔ frequency A=frequency B := by
  obtain ⟨W,w,e⟩ := h.member a
  obtain ⟨L,l,f⟩ := h.member b
  rw [e,f]
  exact reads_eq w l h.small

theorem Family.decode_one (h : Family k ((k-3)/4) ((k-3)%4)) (D : World)
    (a : JointOptimal D.A k) : W ∈ guess k (frequency D.A k) ↔ D.Reading ((k-3)/4) W := by
  rw [guess_mem,h.read_iff D a]
  obtain ⟨L,l,f⟩ := h.member a
  rw [f]
  exact and_congr_right fun w => (reads_eq w l h.small).trans eq_comm

theorem Family.guess_valid (h : Family k ((k-3)/4) ((k-3)%4)) (z : ℕ) :
    (guess k z).Nonempty ↔ ∃ A, JointOptimal A k ∧ frequency A k=z := by
  constructor
  · rintro ⟨W,w⟩
    obtain ⟨u,e⟩ := guess_mem.mp w
    obtain ⟨A,a,f⟩ := h.realize W u
    exact ⟨A,a,(congrFun f k).trans e⟩
  rintro ⟨A,a,rfl⟩
  obtain ⟨W,w,e⟩ := h.member a
  exact ⟨W,guess_mem.mpr ⟨w,(congrFun e k).symm⟩⟩

theorem Family.guess_exact (h : Family k ((k-3)/4) ((k-3)%4)) (a : JointOptimal A k) :
    ∃ W, guess k (frequency A k)={W,W.reverse} := by
  obtain ⟨W,w,e⟩ := h.member a
  refine ⟨W,?_⟩
  ext L
  rw [guess_mem,e,mem_insert,mem_singleton]
  obtain ⟨x,y⟩ := words_iff.mp w
  constructor
  · rintro ⟨p,f⟩
    obtain ⟨l,s⟩ := words_iff.mp p
    exact (Low.bottom_iff k l x (s.le.trans h.small) (s.trans y.symm)).mp f
  rintro (rfl|rfl)
  · exact ⟨w,rfl⟩
  exact ⟨reverse_words w,(Low.bottom_iff k (by simpa using x) x
    (by simpa using y.le.trans h.small) (by simp)).mpr (.inr rfl)⟩

open scoped Classical

theorem four_bottom (a : JointOptimal A 4) :
    (frequency A=frequency best4_0.toFinset ∧ frequency A 4=30) ∨
    (frequency A=frequency best4_3.toFinset ∧ frequency A 4=64) := by
  rcases four_cases a with ⟨p,_⟩|⟨p,_⟩
  · exact .inl ⟨p,(congrFun p 4).trans ((best4_0_checked.bins 4).trans (by decide +kernel))⟩
  exact .inr ⟨p,(congrFun p 4).trans ((best4_3_checked.bins 4).trans (by decide +kernel))⟩

theorem across_bottom (g : CompleteLaw) (v : T 6=1)
    (t : 1≤k) (a : JointOptimal A k) (b : JointOptimal B k) :
    frequency A k=frequency B k ↔ frequency A=frequency B := by
  by_cases h : 7≤k
  · exact (g _ h).bottom a b
  refine ⟨fun f => ?_,fun e => congrFun e k⟩
  by_cases q : k=4
  · subst k
    rcases four_bottom a with ⟨p,x⟩|⟨p,x⟩ <;> rcases four_bottom b with ⟨y,z⟩|⟨y,z⟩
    · exact p.trans y.symm
    · omega
    · omega
    exact p.trans y.symm
  obtain ⟨v1,v2,v3,_,v5⟩ := T_initial
  have p : T k=1 := by
    rcases show k=1 ∨ k=2 ∨ k=3 ∨ k=5 ∨ k=6 by omega with rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨z,y⟩ := Set.ncard_eq_one.mp p
  have x : frequency A ∈ jointSpectra k := ⟨A,a,rfl⟩
  have w : frequency B ∈ jointSpectra k := ⟨B,b,rfl⟩
  rw [y,Set.mem_singleton_iff] at x w
  exact x.trans w.symm

end Hex.Honey.Radial

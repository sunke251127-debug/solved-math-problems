import Arms

/-! Each potentially reversible string has a binary encoding.
Its reversal is a word reversal, with complementation on one side. -/
namespace Hex.Honey.Charge
open Finset Series

def coded (b : Bool) : List Bool → Signal 0
  | [] => .beginAt (bit false)
  | [x] => .beginAt (bit x)
  | x::y::L => .add (port b x) (coded b (y::L))

def row (b : Bool) : List Bool → Arm
  | [] => ⟨0,∅⟩
  | [x] => atom b x
  | x::y::L => (arm b x).place (row b (y::L))

def reflectWord (b : Bool) (L : List Bool) := L.reverse.map (toggle b)

variable {x y b : Bool} {L K : List Bool}

theorem len_reflect (b : Bool) (L : List Bool) : (reflectWord b L).length=L.length := by
  simp [reflectWord]

theorem coded_len (b : Bool) (L : List Bool) (h : L ≠ []) : (coded b L).len+1=L.length := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y L => simpa [coded,Signal.len] using ih (by simp)

theorem coded_pure (b : Bool) (L : List Bool) : (coded b L).pure b := by
  induction L with
  | nil => trivial
  | cons x L ih =>
    cases L with
    | nil => trivial
    | cons y L => exact ⟨(port_iff ..).mpr ⟨_,rfl⟩,ih⟩

theorem coded_inv (h : L ≠ []) (g : K ≠ []) (e : coded b L=coded b K) : L=K := by
  induction L generalizing K with
  | nil => contradiction
  | cons x L ih =>
    obtain _|⟨y,K⟩ := K
    · contradiction
    cases L <;> cases K <;> simp only [coded,Signal.add.injEq,Signal.beginAt.injEq,
      reduceCtorEq] at e
    · rw [bit_inj e]
    exact congrArg₂ List.cons (port_inj b e.1) (ih (by simp) (by simp) e.2)

theorem code_exists {W : Signal 0} (h : W.pure b) :
    ∃ L : List Bool, L.length=W.len+1 ∧ W=coded b L := by
  induction W with
  | beginAt i =>
    have y : ∀ i : Fin (seeds 0), ∃ x, i=bit x := by
      change ∀ i : Fin 2, ∃ x, i=bit x
      decide
    obtain ⟨x,e⟩ := y i
    exact ⟨[x],rfl,congrArg Signal.beginAt e⟩
  | add i W ih =>
    obtain ⟨x,e⟩ := (port_iff ..).mp h.1
    obtain ⟨L,z,g⟩ := ih h.2
    obtain _|⟨y,L⟩ := L
    · simp at z
    exact ⟨x::y::L,congrArg Nat.succ z,by rw [e,g];rfl⟩

theorem row_cells (b : Bool) (L : List Bool) (h : L ≠ []) :
    basic.draw (coded b L)=(row b L).body := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y L =>
      rw [coded,Atlas.draw,ih (by simp)]
      rfl

theorem row_snoc (b x : Bool) (L : List Bool) (h : L ≠ []) :
    row b (L++[x])=(row b L).place ((bridgeArm b).place (atom b x)) := by
  induction L with
  | nil => contradiction
  | cons y L ih =>
    cases L with
    | nil =>
      simp only [List.cons_append,List.nil_append,row,break_up,Arm.place_assoc]
    | cons z L =>
      rw [List.cons_append,show row b (y::((z::L)++[x]))=(arm b y).place (row b ((z::L)++[x])) by rfl,
        ih (by simp),row,Arm.place_assoc]

theorem flip_row (b : Bool) (L : List Bool) (h : L ≠ []) :
    (row b L).flip b=row b (reflectWord b L) := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    cases L with
    | nil => exact flip_atom b x
    | cons y L =>
      have f : reflectWord b (x::y::L)=reflectWord b (y::L)++[toggle b x] := by
        simp [reflectWord]
      rw [f,row_snoc _ _ _ (by simp [reflectWord]),row,break_up,
        Arm.flip_place,Arm.flip_place,flip_bridge,flip_atom,ih (by simp)]

theorem coded_turn (b : Bool) (L : List Bool) (h : L ≠ []) :
    Mirrors (basic.draw (coded b L)) (basic.draw (coded b (reflectWord b L))) b := by
  have z : reflectWord b L ≠ [] := by simpa [reflectWord] using h
  rw [row_cells _ _ h,row_cells _ _ z,← flip_row _ _ h]
  exact ⟨_,rfl⟩

end Hex.Honey.Charge

import EditCode.Reduction

namespace EditCode
namespace ProfileCensus

instance (m : Matrix3) : Decidable (Balanced m) :=
  inferInstanceAs (Decidable ((∀ i, RowSum m i = 12) ∧ (∀ j, ColSum m j = 12)))

def allowed (p : Corners) (k : Nat) : Bool :=
  decide (p.a + p.b ≤ 12 ∧ p.c + p.d ≤ 12 ∧ p.a + p.c ≤ 12 ∧ p.b + p.d ≤ 12 ∧
          12 ≤ p.a + p.b + p.c + p.d ∧ matrixPeak p.matrix = k)

def cornerBlock (a b : Nat) : List Corners :=
  (List.range 8).flatMap fun c => (List.range 8).map fun d => ⟨a,b,c,d⟩

def block (k a b : Nat) : List Corners := (cornerBlock a b).filter (fun p => allowed p k)

def profiles (k : Nat) : List Corners :=
  (List.range 8).flatMap fun a => (List.range 8).flatMap fun b => block k a b

theorem mem_profiles_of_matrix {m : Matrix3} (hm : Balanced m) (h : ∀ i j, m i j ≤ 7) :
    cornersOf m ∈ profiles (matrixPeak m) := by
  obtain ⟨hr,hc⟩ := hm
  have hs0 := hr 0
  have hs1 := hr 1
  have hs2 := hr 2
  have ht0 := hc 0
  have ht1 := hc 1
  dsimp [RowSum, ColSum] at hs0 hs1 hs2 ht0 ht1
  have fits : allowed (cornersOf m) (matrixPeak m) = true := by
    simp only [allowed, decide_eq_true_eq, recover_matrix ⟨hr,hc⟩, and_true]
    dsimp [cornersOf]
    omega
  simp only [profiles, block, cornerBlock, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
  exact ⟨m 0 0, by have := h 0 0; omega, m 0 1, by have := h 0 1; omega,
    ⟨m 1 0, by have := h 1 0; omega, m 1 1, by have := h 1 1; omega, rfl⟩,fits⟩

/-- A simultaneous reordering of the three row and column labels. -/
abbrev Axes := Fin 3 × Fin 3 × Fin 3
def axes : List Axes := [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

def relabel (a : Axes) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => a.1
  | 1 => a.2.1
  | _ => a.2.2

theorem axes_bijective : ∀ a ∈ axes,
    (∀ i j, relabel a i = relabel a j → i = j) ∧ (∀ j, ∃ i, relabel a i = j) := by decide

def transform (m : Matrix3) (a : Axes) (transpose : Bool) : Matrix3 :=
  if transpose then fun i j => m (relabel a j) (relabel a i)
  else fun i j => m (relabel a i) (relabel a j)

def images (p : Corners) : List Corners :=
  axes.flatMap fun a =>
    [cornersOf (transform p.matrix a false), cornersOf (transform p.matrix a true)]

private def rank (p : Corners) := ((p.a * 8 + p.b) * 8 + p.c) * 8 + p.d

private def least (p : Corners) : List Corners → Corners
  | [] => p
  | x :: xs => let r := least p xs; if rank x ≤ rank r then x else r

private theorem least_mem (p : Corners) (xs : List Corners) : least p xs ∈ p :: xs := by
  induction xs with
  | nil => simp [least]
  | cons x xs ih =>
    simp only [least]
    split
    · simp
    · simp only [List.mem_cons] at ih ⊢
      rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

def representative (p : Corners) : Corners := least p (images p)

theorem representative_image (p : Corners) :
    representative p = p ∨ ∃ a ∈ axes, ∃ b : Bool,
      representative p = cornersOf (transform p.matrix a b) := by
  have h := least_mem p (images p)
  change representative p ∈ p :: images p at h
  rcases List.mem_cons.mp h with h | h
  · exact Or.inl h
  · obtain ⟨a,ha, hi⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi
    · exact Or.inr ⟨a,ha,false,hi⟩
    · exact Or.inr ⟨a,ha,true,hi⟩

private def unique : List Corners → List Corners
  | [] => []
  | x :: xs => let ys := unique xs; if x ∈ ys then ys else x :: ys

private theorem mem_unique (x : Corners) (xs : List Corners) : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    simp only [unique]
    split
    · rename_i hy
      simp only [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact ih.mp hy
        · exact h
    · simp [ih]

def representatives (k : Nat) : List Corners :=
  unique ((profiles k).map representative)

theorem mem_representatives {q : Corners} {k : Nat} : q ∈ representatives k ↔
    ∃ p ∈ profiles k, representative p = q := by simp [representatives, mem_unique]

theorem covers {m : Matrix3} (hm : Balanced m) (h : ∀ i j, m i j ≤ 7) :
    representative (cornersOf m) ∈ representatives (matrixPeak m) := by
  simp only [representatives, mem_unique, List.mem_map]
  exact ⟨_, mem_profiles_of_matrix hm h, rfl⟩

end ProfileCensus
end EditCode

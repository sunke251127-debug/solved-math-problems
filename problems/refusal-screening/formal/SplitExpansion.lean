import SplitWords

/-! List expansions for products. The lists are used only in the soundness proof. -/
namespace Screening.Split.Packet

def Span (k : ℕ) (l : List ℕ) := ∀ i ∈ l, Small k i

def mix (l r : List ℕ) := l.flatMap (fun i => r.map fun j => i+j)

theorem Span.up {k u : ℕ} {l : List ℕ} (h : Span k l) (p : k ≤ u) :
    Span u l := fun i m => (h i m).up p

theorem Span.add {k : ℕ} {l r : List ℕ} (x : Span k l) (y : Span k r) :
    Span k (l ++ r) := fun i m => (List.mem_append.mp m).elim (x i) (y i)

theorem Span.mix {k u : ℕ} {l r : List ℕ} (x : Span k l) (y : Span u r) :
    Span (k+u) (mix l r) := by
  intro n m
  obtain ⟨i,h,a⟩ := List.mem_flatMap.mp m
  obtain ⟨j,g,rfl⟩ := List.mem_map.mp a
  exact (x i h).add (y j g)

theorem mix_len (l r : List ℕ) : (mix l r).length = l.length * r.length := by
  induction l with
  | nil => simp [mix]
  | cons a l ih =>
    unfold mix at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
    ring

theorem eval_mix {α : Type} [Semiring α] (v : ℕ → α) (l r : List ℕ)
    (h : ∀ i ∈ l, ∀ j ∈ r, v (i+j)=v i*v j) :
    ((mix l r).map v).sum = (l.map v).sum*(r.map v).sum := by
  have per (i : ℕ) (s : List ℕ) (h' : ∀ j ∈ s, v (i+j) = v i*v j) :
      ((s.map fun j => i+j).map v).sum = v i*(s.map v).sum := by
    induction s with
    | nil => simp
    | cons j s ih =>
      simp only [List.map_cons,List.sum_cons,h' j List.mem_cons_self,mul_add]
      rw [ih (fun a m => h' a (List.mem_cons_of_mem _ m))]
  induction l with
  | nil => simp [mix]
  | cons i l ih =>
    have key : mix (i::l) r = (r.map fun j => i+j) ++ mix l r := rfl
    rw [key,List.map_append,List.sum_append,per i r (h i List.mem_cons_self),
      ih (fun a m => h a (List.mem_cons_of_mem _ m)),List.map_cons,List.sum_cons,add_mul]

theorem code_mix (l r : List ℕ) : code (mix l r) = code l * code r :=
  eval_mix (fun i => base^i) l r (fun _ _ _ _ => pow_add ..)

theorem cost_mix (p : Six ℕ) {k u : ℕ} {l r : List ℕ}
    (x : Span k l) (y : Span u r) (sz : k+u ≤ 6) :
    cost p (mix l r) = cost p l * cost p r :=
  eval_mix (word p) l r (fun _ a _ b => word_mul _ (x _ a) (y _ b) sz)

theorem code_add (l r : List ℕ) : code (l++r) = code l + code r := by
  simp [code]

theorem cost_add (p : Six ℕ) (l r : List ℕ) :
    cost p (l++r) = cost p l + cost p r := by
  simp [cost]

end Screening.Split.Packet

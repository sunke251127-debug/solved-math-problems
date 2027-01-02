import SplitIndices
import SplitRates

/-! Uniqueness and multiplicativity of a six-variable Kronecker encoding. -/
namespace Screening.Split.Packet

structure Six (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α

def Small (k w : ℕ) : Prop :=
  ∃ a b c d e f, w=loc a b c d e f ∧
    a+b+c+d+e+f ≤ k

def word (p : Six ℕ) (w : ℕ) : ℚ :=
  let i := decode w
  (p.a:ℚ)^(i%7) * (p.b:ℚ)^(i/7%7) * (p.c:ℚ)^(i/49%7) *
  (p.d:ℚ)^(i/343%7) * (p.e:ℚ)^(i/2401%7) * (p.f:ℚ)^(i/16807%7)

theorem Small.up {n i k : ℕ} (h : Small n i) (b : n ≤ k) : Small k i := by
  obtain ⟨a,b',c,d,e,f,rfl,t⟩ := h
  exact ⟨a,b',c,d,e,f,rfl,by omega⟩

theorem word_read (p : Six ℕ) {a b c d e f : ℕ}
    (u : a+b+c+d+e+f ≤ 6) :
    word p (loc a b c d e f) =
      (p.a:ℚ)^a * (p.b:ℚ)^b * (p.c:ℚ)^c * (p.d:ℚ)^d * (p.e:ℚ)^e * (p.f:ℚ)^f := by
  let n := decode (loc a b c d e f)
  have v : n%7=a ∧ n/7%7=b ∧ n/49%7=c ∧ n/343%7=d ∧ n/2401%7=e ∧ n/16807%7=f := by
    unfold n
    rw [read_loc u]
    omega
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := v
  unfold n at ha hb hc hd he hf
  simp only [word,ha,hb,hc,hd,he,hf]

theorem Small.add {i j k l : ℕ} (x : Small k i) (y : Small l j) :
    Small (k+l) (i+j) := by
  obtain ⟨a,b,c,d,e,f,rfl,_⟩ := x
  obtain ⟨g,h,u,v,s,t,rfl,_⟩ := y
  exact ⟨a+g,b+h,c+u,d+v,e+s,f+t,by unfold loc;omega,by omega⟩

theorem word_mul (p : Six ℕ) {i j k l : ℕ} (x : Small k i) (y : Small l j)
    (sz : k+l ≤ 6) : word p (i+j) = word p i * word p j := by
  obtain ⟨a,b,c,d,e,f,rfl,_⟩ := x
  obtain ⟨g,h,u,v,s,t,rfl,_⟩ := y
  rw [show loc a b c d e f + loc g h u v s t =
      loc (a+g) (b+h) (c+u) (d+v) (e+s) (f+t) by unfold loc; omega,
      word_read p (by omega),word_read p (by omega),word_read p (by omega)]
  simp only [pow_add]
  ring

theorem word_zero (p : Six ℕ) : word p 0 = 1 := by
  simpa only [loc,zero_add,mul_zero,pow_zero,one_mul] using
    word_read p (a:=0) (b:=0) (c:=0) (d:=0) (e:=0) (f:=0) (by decide)

def cost (p : Six ℕ) (l : List ℕ) : ℚ := (l.map (word p)).sum

theorem cost_mono (p : Six ℕ) {l r : List ℕ} (h : ∀ i, r.count i ≤ l.count i) :
    cost p r ≤ cost p l := by
  induction r generalizing l with
  | nil =>
    simp only [cost,List.map_nil,List.sum_nil]
    apply List.sum_nonneg
    intro x m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    unfold word
    positivity
  | cons a r ih =>
    have m : a ∈ l := List.count_pos_iff.mp
      (lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_cons_self : a ∈ a::r)) (h a))
    have t : ∀ i, r.count i ≤ (l.erase a).count i := by
      intro i
      specialize h i
      by_cases e : i=a
      · subst i
        rw [List.count_cons_self] at h
        rw [List.count_erase_self]
        omega
      rw [List.count_cons_of_ne (Ne.symm e)] at h
      rwa [List.count_erase_of_ne e]
    have per := ((List.perm_cons_erase m).map (word p)).sum_eq
    unfold cost
    rw [per,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact add_le_add_right (ih t) _

end Screening.Split.Packet

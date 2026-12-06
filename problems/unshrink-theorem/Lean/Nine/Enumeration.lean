import Nine.Triple

namespace Nine

/-- The inclusive interval is empty when its endpoints are reversed. -/
private def interval (lo hi : Nat) : List Nat := List.range' lo (hi+1-lo)

private theorem mem_interval {lo hi n : Nat} (hlo : lo ≤ n) (hhi : n ≤ hi) :
    n ∈ interval lo hi := by
  apply List.mem_range'.mpr
  exact ⟨n-lo, by omega, by simp; omega⟩

/-- Enumerate sorted triples with entries in [78,cap] and the given sum. -/
def triples (cap s : Nat) : List Triple :=
  (interval (max 78 (s-2*cap)) (min cap (s/3))).flatMap fun x =>
    (interval (max x (s-x-cap)) (min cap ((s-x)/2))).map fun y =>
      ⟨x,y,s-x-y⟩

private theorem mem_triples {cap a b c : Nat} (hl : 78 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hu : c ≤ cap) : (⟨a,b,c⟩ : Triple) ∈ triples cap (a+b+c) := by
  apply List.mem_flatMap.mpr
  refine ⟨a, mem_interval (by omega) (by omega), List.mem_map.mpr ?_⟩
  exact ⟨b, mem_interval (by omega) (by omega), by congr 1; omega⟩

/-- Possible sums of the first and second consecutive triples. -/
def sumPairs (m : Nat) : List (Nat × Nat) :=
  (interval 234 (m*m/3)).flatMap fun s =>
    (interval (max s (m*m-s-3*(2*m+76))) ((m*m-s)/2)).map fun t => (s,t)

private theorem mem_sumPairs {m s t u : Nat} (hs : 234 ≤ s) (hst : s ≤ t)
    (htu : t ≤ u) (hcap : u ≤ 3*(2*m+76)) (htot : s+t+u = m*m) :
    (s,t) ∈ sumPairs m := by
  apply List.mem_flatMap.mpr
  exact ⟨s, mem_interval (by omega) (by omega),
    List.mem_map.mpr ⟨t, mem_interval (by omega) (by omega), rfl⟩⟩

theorem core_of_blocks {m : Nat}
    (h : ∀ st ∈ sumPairs m, ∀ a ∈ triples (2*m+76) st.1,
      ∀ b ∈ triples (2*m+76) st.2, ∀ c ∈ triples (2*m+76) (m*m-st.1-st.2),
      a.z ≤ b.x → b.z ≤ c.x → Partition (odds m) (a.vals ++ b.vals ++ c.vals)) :
    CoreCase m := by
  intro ts hlen hord hb hsum
  rcases ts with _ | ⟨a, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨b, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨c, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨d, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨e, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨f, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨g, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨j, ts⟩
  · simp at hlen
  rcases ts with _ | ⟨k, ts⟩
  · simp at hlen
  have ht : ts = [] := by simpa using hlen
  subst ts
  simp at hb
  simp [List.pairwise_cons] at hord
  simp at hsum
  have ha := mem_triples (cap := 2*m+76) (a := a) (b := b) (c := c)
    (by omega) (by omega) (by omega) (by omega)
  have hd := mem_triples (cap := 2*m+76) (a := d) (b := e) (c := f)
    (by omega) (by omega) (by omega) (by omega)
  have hg := mem_triples (cap := 2*m+76) (a := g) (b := j) (c := k)
    (by omega) (by omega) (by omega) (by omega)
  have hp := mem_sumPairs (m := m) (s := a+b+c) (t := d+e+f) (u := g+j+k)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have heq : m*m-(a+b+c)-(d+e+f) = g+j+k := by omega
  exact h _ hp _ ha _ hd _ (heq.symm ▸ hg) (show c ≤ d by omega) (show f ≤ g by omega)

end Nine

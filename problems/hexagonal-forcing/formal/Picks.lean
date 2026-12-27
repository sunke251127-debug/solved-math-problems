import LeafReal

/-! Bounded subset search with an incompatibility graph. If an object is
included, all pairs incompatible in either order are removed at once. -/
namespace Hex.Honey
open Finset
namespace Picks
variable {α : Type} [DecidableEq α] (hit : α → α → Bool)

def free (a b : α) := !(hit a b || hit b a)
def generate : ℕ → ℕ → List α → List (List α)
  | _,0,_ => [[]]
  | 0,_+1,_ => []
  | _+1,_+1,[] => []
  | fuel+1,n+1,x::xs =>
      (generate fuel n (xs.filter (free hit x))).map (x::·) ++ generate fuel (n+1) xs

theorem cover {L : List α} {S : Finset α} {n d}
    (m : ∀ x ∈ S, x ∈ L) (a : ∀ x ∈ S, ∀ y ∈ S, hit x y=true → False)
    (h : S.card=n) (v : L.length ≤ d) :
    ∃ W ∈ generate hit d n L, W.toFinset=S := by
  induction d generalizing L S n with
  | zero =>
    have w : L=[] := List.length_eq_zero_iff.mp (by omega)
    have e : S=∅ := eq_empty_iff_forall_notMem.mpr (by simpa [w] using m)
    rw [e,card_empty] at h
    subst n
    exact ⟨[],by simp [generate],by simp [e]⟩
  | succ d ih =>
    cases n with
    | zero =>
      have := card_eq_zero.mp h
      exact ⟨[],by simp [generate],by simp [this]⟩
    | succ n =>
      cases L with
      | nil =>
        obtain ⟨x,t⟩ := card_pos.mp (by omega : 0 < S.card)
        exact (List.not_mem_nil (m _ t)).elim
      | cons x xs =>
        have l : xs.length ≤ d := Nat.le_of_succ_le_succ v
        rw [generate]
        by_cases g : x ∈ S
        · have inc : ∀ y ∈ S.erase x, y ∈ xs.filter (free hit x) := by
            intro y u
            obtain ⟨k,z⟩ := mem_erase.mp u
            exact List.mem_filter.mpr ⟨(List.mem_cons.mp (m _ z)).resolve_left k,by
              simp [free,Bool.eq_false_iff.mpr (a x g y z),Bool.eq_false_iff.mpr (a y z x g)]⟩
          obtain ⟨W,p,q⟩ := ih inc
            (fun y u z e => a _ (mem_of_mem_erase u) _ (mem_of_mem_erase e))
            (show (S.erase x).card=n by rw [card_erase_of_mem g,h];omega)
            ((List.length_filter_le ..).trans l)
          exact ⟨x::W,List.mem_append_left _ (List.mem_map_of_mem p),by simp [q,g]⟩
        have inc : ∀ y ∈ S, y ∈ xs := by
          intro y u
          exact (List.mem_cons.mp (m _ u)).resolve_left (fun e => g (e ▸ u))
        obtain ⟨W,p,q⟩ := ih inc a h l
        exact ⟨W,List.mem_append_right _ p,q⟩

end Picks
end Hex.Honey

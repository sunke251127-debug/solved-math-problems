import CutHitting
import ProfileTen

/-! A failed selection must identify two actual optimal systems, which can both be taken asymmetric. Only necessary tests are retained for the lower bounds. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Sections
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate}
variable {w : List ℕ} {L : Ledger} {x y : Frame} {m : ℕ}

variable {s : Finset ℕ} {u v e ban : List ℕ}

def samples := album.map (fun b => b.2.2)

def Discriminates (s : Finset ℕ) :=
  ∀ u ∈ samples, ∀ v ∈ samples, (∀ m ∈ s, u.count m=v.count m) → u=v

theorem sample_exists {l : List ℕ} (h : l ∈ samples) :
    ∃ D : World, Optimal D.A 10 ∧ Asymmetric D.A ∧
      ∃ b ∈ album, Exhibits D.A b.1 ∧ b.2.2=l := by
  obtain ⟨b,p,rfl⟩ := List.mem_map.mp h
  have g : b.1 ∈ shelf := by
    rw [← album_all]
    exact List.mem_map_of_mem p
  obtain ⟨D,d,a⟩ := asymmetric_world g
  exact ⟨D,d.1,a,b,p,d,rfl⟩

theorem necessary (r : Resolves s) : Discriminates s := by
  intro u c v d e
  obtain ⟨D,a,_,x,p,j,rfl⟩ := sample_exists c
  obtain ⟨E,b,_,y,q,k,rfl⟩ := sample_exists d
  have h := r a b (by
    intro m z
    rw [entry_tally p j,entry_tally q k]
    exact e m z)
  have w : x=y := List.inj_on_of_nodup_map album_nodup p q ((same_tree_iff j k).mp h)
  rw [w]

abbrev Trial := List ℕ × List ℕ × List ℕ

def Sound (ban : List ℕ) (t : Trial) :=
  t.1 ∈ samples ∧ t.2.1 ∈ samples ∧ t.1 ≠ t.2.1 ∧
  ∀ m ∈ t.1 ++ t.2.1, m ∈ ban ∨ m ∈ t.2.2 ∨ t.1.count m=t.2.1.count m

instance soundDec (ban : List ℕ) (t : Trial) : Decidable (Sound ban t) := by
  unfold Sound
  infer_instance

def Avoids (s : Finset ℕ) (ban : List ℕ) := ∀ m ∈ s, m ∉ ban

theorem hits (r : Discriminates s) (av : Avoids s ban) (a : Sound ban (u,v,e)) :
    ∃ m ∈ e, m ∈ s := by
  obtain ⟨h,l,d,t⟩ := a
  by_contra! z
  apply d
  apply r u h v l
  intro m p
  by_cases b : m ∈ u++v
  · exact ((t m b).resolve_left (av m p)).resolve_left (fun v => z m v p)
  simp only [List.mem_append,not_or] at b
  rw [List.count_eq_zero_of_not_mem b.1,List.count_eq_zero_of_not_mem b.2]

def demands (ts : List Trial) : Tests := ts.map (fun t => t.2.2)

theorem meets_all {ts : List Trial} (r : Discriminates s) (av : Avoids s ban)
    (h : ∀ t ∈ ts, Sound ban t) : Meets s (demands ts) := by
  intro e v
  obtain ⟨t,b,rfl⟩ := List.mem_map.mp v
  exact hits r av (h t b)

end Sections
end Hex.Honey.Books

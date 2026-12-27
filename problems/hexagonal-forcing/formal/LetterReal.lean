import WordParts
import Letter2Step
import Letter3Step
import Letter4Step
import Letter5Step
import Letter6Step

/-! From cell coordinates to the exact two-port transfers for each
size. Each region is checked separately, before any gluing. -/
namespace Hex.Honey.Charge
open Cases
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Letter2

theorem certified : RealStep false true 13 bridgeForm := by
  have p := mesh.toMesh.physical fit.good.valid
  have a := all_tags.biport (b₁:=false) (b₂:=true) fit.good arcs law
    (black (p.adjacent _ _ inlet)) (black (p.adjacent _ _ outlet))
  rw [ports.1,ports.2] at a
  exact ⟨mesh.patch,tip,mesh.toLayout.shell fit.positive fit.shell,p,by decide,
    mesh.first_port begins,Layout.exit_ok ends,inlet,outlet,_,_,_,_,a fee,fun z u v => entries z u v⟩

end Letter2

namespace Letter3

theorem certified : RealStep true false 22 (letterForm 0) := by
  have p := mesh.toMesh.physical fit.good.valid
  have a := all_tags.biport (b₁:=true) (b₂:=false) fit.good arcs law
    (black (p.adjacent _ _ inlet)) (black (p.adjacent _ _ outlet))
  rw [ports.1,ports.2] at a
  exact ⟨mesh.patch,tip,mesh.toLayout.shell fit.positive fit.shell,p,by decide,
    mesh.first_port begins,Layout.exit_ok ends,inlet,outlet,_,_,_,_,a fee,fun z u v => entries z u v⟩

end Letter3

namespace Letter4

theorem certified : RealStep true false 31 (letterForm 1) := by
  have p := mesh.toMesh.physical fit.good.valid
  have a := all_tags.biport (b₁:=true) (b₂:=false) fit.good arcs law
    (black (p.adjacent _ _ inlet)) (black (p.adjacent _ _ outlet))
  rw [ports.1,ports.2] at a
  exact ⟨mesh.patch,tip,mesh.toLayout.shell fit.positive fit.shell,p,by decide,
    mesh.first_port begins,Layout.exit_ok ends,inlet,outlet,_,_,_,_,a fee,fun z u v => entries z u v⟩

end Letter4

namespace Letter5

theorem certified : RealStep true false 40 (letterForm 2) := by
  have p := mesh.toMesh.physical fit.good.valid
  have a := all_tags.biport (b₁:=true) (b₂:=false) fit.good arcs law
    (black (p.adjacent _ _ inlet)) (black (p.adjacent _ _ outlet))
  rw [ports.1,ports.2] at a
  exact ⟨mesh.patch,tip,mesh.toLayout.shell fit.positive fit.shell,p,by decide,
    mesh.first_port begins,Layout.exit_ok ends,inlet,outlet,_,_,_,_,a fee,fun z u v => entries z u v⟩

end Letter5

namespace Letter6

theorem certified : RealStep true false 49 (letterForm 3) := by
  have p := mesh.toMesh.physical fit.good.valid
  have a := all_tags.biport (b₁:=true) (b₂:=false) fit.good arcs law
    (black (p.adjacent _ _ inlet)) (black (p.adjacent _ _ outlet))
  rw [ports.1,ports.2] at a
  exact ⟨mesh.patch,tip,mesh.toLayout.shell fit.positive fit.shell,p,by decide,
    mesh.first_port begins,Layout.exit_ok ends,inlet,outlet,_,_,_,_,a fee,fun z u v => entries z u v⟩

end Letter6

theorem has_letter {d : ℕ} (b : d<4) :
    RealStep true false (22+9*d) (letterForm d) := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  · exact Letter3.certified
  · exact Letter4.certified
  · exact Letter5.certified
  exact Letter6.certified

theorem ready_word {r : ℕ} {W : List ℕ} (h : r+W.sum<4) : readyFor r W := by
  induction W using List.reverseRecOn with
  | nil => exact ready_seed (by simpa using h)
  | append_singleton W d ih =>
    simp only [List.sum_append,List.sum_cons,List.sum_nil] at h
    exact ready_extend (ih (by omega)) Letter2.certified (has_letter (by omega))

end Hex.Honey.Charge

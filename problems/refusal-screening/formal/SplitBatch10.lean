import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b51_44 : Passed (side (side (side (side (side (high (high (high (high (side (side (high (high (test .odd true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .d .c false) .a .c true) .a .e true) .a .f true) .a .d false) :=
  ⟨(e .a .c (e .b .e o (s .b o o)) (e .b .e o (s .b o o))), by decide +kernel⟩

theorem b51_45 : Passed (side (side (high (high (high (high (side (side (high (high (test .odd true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .c .d true) .c .e false) :=
  ⟨(e .a .d o (e .a .e o (e .a .c o (e .a .d o (e .a .e o o))))), by decide +kernel⟩

theorem b51_46 : Passed (side (side (high (high (high (high (side (side (high (high (test .odd true) .a) .a) .f .c false) .e .f true) .e) .e) .e) .e) .c .d true) .e .c true) :=
  ⟨(e .a .c o (e .a .d o (e .a .e o (e .a .c o (e .a .d o o))))), by decide +kernel⟩

theorem b51_47 : Passed (low (low (side (high (high (test .odd true) .a) .a) .c .f true) .c) .d) :=
  ⟨(c .c .d (s .c (s .c o (e .a .c (s .c o (s .c o (s .c o o))) o)) (s .c (e .a .c (s .c o o) o) (e
    .a .c (s .c o (s .c o o)) (e .a .d o (e .a .c o o))))) (s .c (s .c o (e .a .c (s .c o (s .c o
    o)) (e .a .c o o))) (s .c (s .c o (e .a .c (s .c o o) (e .a .c o o))) (s .c (e .a .c (s .c o
    o) (e .a .c o o)) (s .c (e .a .c o (e .a .c o o)) (e .a .d o (e .a .c (e .b .c o o) (e .a .d o
    (s .a o (s .a o o)))))))))), by decide +kernel⟩

theorem b51_48 : Passed (low (high (low (side (high (high (test .odd true) .a) .a) .c .f true) .c) .d) .d) :=
  ⟨(c .c .d (s .c (s .c o (e .a .c (s .c o o) o)) (e .a .c (s .d (s .c o o) (s .c o o)) (e .a .d (s
    .d o o) (e .a .c o o)))) (s .c (s .c o (e .a .c o (e .a .c o o))) (s .c (e .a .c o (e .a .c o
    o)) (s .c (e .a .c o (e .a .c o o)) (e .a .d o (e .a .c (e .b .c o (s .b o o)) (e .a .d (s .b
    o o) (s .a (s .a o o) (s .a o o))))))))), by decide +kernel⟩

theorem b51_49 : Passed (low (high (high (low (side (high (high (test .odd true) .a) .a) .c .f true) .c) .d) .d) .d) :=
  ⟨(c .c .d (s .c (s .c o (e .a .c (s .c o o) o)) (e .a .c (s .d o o) (e .a .d (s .d o o) (e .a .c o
    o)))) (s .c (e .a .c (s .c o o) (e .a .c o o)) (s .c (e .a .c o (e .a .c o o)) (e .a .d o (e
    .a .c (e .b .c o (s .b o o)) (e .a .d (s .b o o) (s .a (s .a o o) (s .a (s .a o o) o)))))))), by decide +kernel⟩

theorem b51_50 : Passed (low (high (high (high (low (side (high (high (test .odd true) .a) .a) .c .f true) .c) .d) .d) .d) .d) :=
  ⟨(c .c .d (s .c (e .a .c (s .c o (s .c o o)) o) (e .a .c (s .d o o) (e .a .d (s .d o o) (e .a .c o
    o)))) (s .c (e .a .c o (e .a .c o o)) (e .a .d o (e .a .c (e .b .c (s .b o o) (s .b (s .b o o)
    (s .b o o))) (e .a .d (s .b o (s .b o o)) (s .a (s .a o (s .a o o)) (s .b (s .a o o) (s .a o
    o)))))))), by decide +kernel⟩

theorem b51_51 : Passed (side (high (high (high (high (low (side (high (high (test .odd true) .a) .a) .c .f true) .c) .d) .d) .d) .d) .e .c false) :=
  ⟨(c .d .e (e .a .c o (e .a .d o (e .a .e o (e .a .c o (e .a .d o o))))) (e .a .e o (e .a .c o (e .a
    .d o (e .a .e o (e .a .c o o)))))), by decide +kernel⟩

theorem b51_52 : Passed (side (high (high (high (high (low (side (high (high (test .odd true) .a) .a) .c .f true) .c) .d) .d) .d) .d) .c .e true) :=
  ⟨(e .a .e o (e .a .c (e .b .c (s .b o o) (e .b .d (s .c o o) (s .b (s .b o o) (s .b (s .b o o)
    o)))) (e .a .d (e .b .d o (e .a .b (s .b o (s .b o o)) o)) (e .a .e (e .b .d o (s .b o (s .b o
    o))) (s .b (s .a o (s .a o o)) (s .b (s .a o (s .a o o)) (e .b .d (s .a o o) (s .a o o)))))))), by decide +kernel⟩

theorem b51_53 : Passed (low (low (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .d) :=
  ⟨(c .c .d (s .c (e .a .c (s .c o (s .c o o)) o) (e .a .c (s .c o (s .c o o)) (e .a .d o (e .a .c o
    o)))) (s .c (s .c o (e .a .c (s .c o o) (e .a .c o o))) (s .c (e .a .c (s .c o o) (e .a .c o
    o)) (s .c (e .a .c o (e .a .c o o)) (s .c (e .a .c o (s .a o (e .a .c o o))) (e .a .d o (e .a
    .c (e .b .c o o) (s .a o (s .a o (e .a .d o (s .a o (s .a o o)))))))))))), by decide +kernel⟩

theorem b51_54 : Passed (low (high (low (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .d) .d) :=
  ⟨(c .c .d (s .c (e .a .c (s .c o o) o) (e .a .c o (e .a .d o (e .a .c o o)))) (s .c (e .a .c o (e
    .a .c o o)) (s .c (e .a .c o (e .a .c o o)) (s .c (e .a .c o (e .a .c o (s .a o o))) (e .a .d
    o (e .a .c (e .b .c o (s .b o o)) (s .a (s .a o o) (e .a .d o (s .a o (s .a o (s .a o
    o))))))))))), by decide +kernel⟩

theorem b51_55 : Passed (low (high (high (low (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .d) .d) .d) :=
  ⟨(c .c .d (e .a .c (s .d (s .c o o) o) (e .a .d (s .d o o) (e .a .c o o))) (s .c (e .a .c o (e .a
    .c o o)) (s .c (e .a .c o (e .a .c o o)) (e .a .d o (e .a .c (e .b .c o (s .b o o)) (e .a .d
    (s .b o o) (s .a (s .a o o) (s .a (s .a o o) (s .a o (s .a o o)))))))))), by decide +kernel⟩

theorem b51_56 : Passed (side (high (high (high (low (high (side (high (high (test .odd true) .a) .a) .c .f true) .c) .c) .d) .d) .d) .e .c false) :=
  ⟨(c .d .e (e .a .c o (e .a .d o (e .a .e o (e .a .c o (e .a .d o o))))) (s .d (e .a .c o (e .a .d o
    (e .a .c o (e .a .d o (s .a o o))))) (e .a .e o (e .a .c o (e .a .d o (s .a o (e .a .e o (e .a
    .c o o)))))))), by decide +kernel⟩

end Screening.Split.Packet

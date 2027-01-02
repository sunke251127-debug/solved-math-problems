import SplitMarks

/-! Kernel checks for successive subtrees. See SplitReplays for the complete partition. -/
namespace Screening.Split.Packet

open Marks
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem b50_10 : Passed (side (high (high (high (high (side (high (high (test .odd false) .a) .a) .c .e true) .c) .c) .c) .c) .d .e true) :=
  ⟨(s .d (e .a .d o (e .a .c o (s .a o (s .a o (e .a .d o (s .a o (s .a o o))))))) (s .d (c .a .c o
    (e .a .d o (s .a o (e .a .d o (s .a o (s .a o (s .a o o))))))) (s .d (c .a .c o (c .a .d o (s
    .a o (c .a .d o (s .a o (s .a o (s .a o o))))))) (s .d (c .a .c o (c .a .d o (s .a o (c .d .a
    (s .a o (s .a o (s .a o (s .a o (s .a o o))))) o)))) (c .a .c (e .a .d o o) (c .a .e (e .c .d
    o o) (s .a (e .b .c o o) (c .d .a (c .e .a (s .a o (s .a o (s .a o (s .a o (s .a o (s .a o
    o)))))) o) (e .c .d (e .b .d o o) o))))))))), by decide +kernel⟩

theorem b51_1 : Passed (low (low (test .odd true) .a) .a) :=
  ⟨k, by decide +kernel⟩

theorem b51_2 : Passed (low (high (low (test .odd true) .a) .a) .a) :=
  ⟨k, by decide +kernel⟩

theorem b51_3 : Passed (side (side (side (high (high (low (test .odd true) .a) .a) .a) .e .b false) .e .d false) .b .c false) :=
  ⟨(s .b (s .b (e .b .c o (s .b o (s .b o (s .b o o)))) (e .c .d (e .b .d o (s .b o (s .b o o))) (s
    .c (s .b o (s .b o o)) (s .c (s .b o o) o)))) (s .c (c .c .d (s .b o (s .b o (e .b .d o (s .b
    o o)))) (c .b .a (c .c .a (s .b (s .b o o) (s .b o o)) (s .c o o)) (s .c o o))) (e .d .e (e .c
    .e (e .b .e o o) (s .c o o)) (s .d (s .c o o) (s .d o o))))), by decide +kernel⟩

theorem b51_4 : Passed (side (side (side (high (high (low (test .odd true) .a) .a) .a) .e .b false) .e .d false) .c .b true) :=
  ⟨(c .c .e (s .b (e .c .d o (s .c o (s .c o (e .b .c (s .c o o) o)))) (c .d .e (e .b .e o (e .b .c o
    (s .b o o))) (e .c .d (s .d o o) (e .b .c o o)))) (s .c (s .c (s .b o (e .b .c o (s .b o o)))
    (s .c (e .b .c o (s .b o o)) (e .c .d (e .b .d o o) (e .a .c o o)))) (s .c (s .c (e .b .c o (s
    .b o o)) (e .c .d (e .b .d o o) (s .c o (e .a .c o o)))) (s .c (s .c (e .b .c o (s .b o o)) (e
    .c .d (e .b .d o o) (e .a .c o o))) (e .d .e (e .b .e o o) (e .a .c o o)))))), by decide +kernel⟩

theorem b51_5 : Passed (side (side (high (high (low (test .odd true) .a) .a) .a) .e .b false) .d .e true) :=
  ⟨(s .d (c .c .b (s .b (s .b (s .b o o) o) (s .b (s .c o o) o)) (s .c (s .c o o) (s .c (e .a .c o o)
    (s .c (e .a .c o o) o)))) (s .d (c .c .b (s .b (s .b o o) o) (s .c o (s .c o o))) (s .d (c .c
    .b o (s .c o o)) (s .d (c .c .b o o) (c .b .c o (c .d .b o o)))))), by decide +kernel⟩

theorem b51_6 : Passed (low (side (high (high (low (test .odd true) .a) .a) .a) .b .e true) .b) :=
  ⟨(s .c (c .b .c (s .c (s .b o o) (s .c (s .b o o) o)) (s .b (s .b o o) (s .b o (s .b o (s .b o
    o))))) (s .c (c .b .c o (s .b o (s .b o (s .b o o)))) (s .c (c .b .c o (s .b o (s .b o o))) (s
    .c (c .b .c o (s .b o o)) (c .b .d (c .c .d o o) o))))), by decide +kernel⟩

theorem b51_7 : Passed (high (side (high (high (low (test .odd true) .a) .a) .a) .b .e true) .b) :=
  ⟨(s .b (s .c (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (c .b .c o (s .b o (s .b o (s
    .b o o)))) (s .c (c .b .c o (s .b o (s .b o o))) (c .b .d (c .c .d o (s .c o o)) (s .b (s .b o
    o) o))))) (s .b (s .c (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (s .c (c .b .c o (s .b
    o (s .b o (s .b o o)))) (c .b .d (c .c .d o (s .c o (s .c o o))) (s .b (s .b o (s .b o o)) (s
    .b (s .b o o) o))))) (s .b (s .c (c .b .c o (s .b o (s .b o (s .b o (s .b o o))))) (c .b .d (c
    .c .d o (s .c o (s .c o (s .c o o)))) (s .b (s .b o (s .b o (s .b o o))) (s .b (s .b o (s .b o
    o)) (s .b (s .b o o) o))))) (c .c .e (c .d .e o (s .d o (s .d o (s .d o (s .d o o))))) (s .c
    (s .c o (s .c o (s .c o (s .c o o)))) (s .c (s .c o (s .c o (s .c o o))) (s .c (s .c o (s .c o
    o)) (s .c (s .c o o) o)))))))), by decide +kernel⟩

theorem b51_8 : Passed (low (low (high (test .odd true) .a) .a) .a) :=
  ⟨k, by decide +kernel⟩

theorem b51_9 : Passed (side (side (side (high (low (high (test .odd true) .a) .a) .a) .e .b false) .e .d false) .b .c false) :=
  ⟨(s .b (s .b (e .b .c o (s .b o (s .b o (s .b o o)))) (s .b (e .b .c o (s .b o (s .b o o))) (e .c
    .d (e .b .d o (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b o o))))) (s .b (s .b (e .b
    .c o (s .b o (s .b o (s .b o o)))) (s .b (e .b .c o (s .b o (s .b o o))) (e .c .d (e .b .d o
    (s .b o (s .b o o))) (s .c (s .b o (s .b o o)) (s .b o o))))) (s .c (c .c .d (s .b o (e .b .d
    o (s .b o (s .b o o)))) (s .c (s .b o (s .b o o)) (s .b (s .b o o) (s .c o o)))) (e .d .e (e
    .c .e (e .b .e o o) (s .c o (s .c o (s .c o o)))) (s .d (s .c o (s .c o (s .c o o))) (s .c (s
    .c o o) (s .c o o))))))), by decide +kernel⟩

theorem b51_10 : Passed (side (side (side (side (high (low (high (test .odd true) .a) .a) .a) .e .b false) .e .d false) .c .b true) .e .c false) :=
  ⟨(s .b (s .b (e .b .c o (s .b o (s .b o (e .a .b o o)))) (e .c .d o (s .c o (s .c o (s .c o (e .b
    .c (e .a .c o o) o)))))) (e .d .e (e .b .e o (s .b o (s .b o (e .b .c o o)))) (s .d (s .b o (s
    .b o (e .b .c o o))) (e .c .d (s .d (s .b o o) o) (s .b o (e .b .c o o)))))), by decide +kernel⟩

theorem b51_11 : Passed (side (side (side (side (high (low (high (test .odd true) .a) .a) .a) .e .b false) .e .d false) .c .b true) .c .e true) :=
  ⟨(s .c (s .c (s .b o (s .b o (e .b .c o o))) (s .c (s .b o (e .b .c o o)) (e .c .d (e .b .d o o) (e
    .a .c o o)))) (s .c (s .c (s .b o (e .b .c o (s .b o o))) (e .c .d (e .b .d o (s .b o o)) (s
    .c (s .b o o) (e .a .c o o)))) (s .c (e .c .d (e .b .d o (s .b o o)) (s .c (s .b o o) (e .a .c
    o o))) (e .d .e (e .b .e o o) (e .a .c o o))))), by decide +kernel⟩

end Screening.Split.Packet

import EditCode.Model
import EditCode.Search

namespace EditCode.Four
abbrev Vertex := Fin 81

/-- Most-significant digit comes first, just as in the six-letter model. -/
def digits (v : Vertex) : List Digit :=
  [v.val / 27, v.val / 9, v.val / 3, v.val].map
      (fun n => ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

/-- The replacement table is verified against the Levenshtein recurrence
below. Bit j in row i records compatibility of words i and j. -/
private def rows : Array Nat := #[
  2413118626201605884829696, 2408385739274743927984128, 2398919965421020014292992,
  2379996704336948409597952, 2342142850308557107530240, 2266435034165382639518208,
  2115021581621269622711296, 1812199666521467957563904, 1206555908379459233527296,
  2412400464185266756649392, 2407013708630822349701440, 2396240485752297343680528,
  2378956246714071928799622, 2340577939498378913382725, 2263820460361839211708611,
  2111403226996329152512022, 1809087460942291527794701, 1204456502339485632823323,
  2044774037793394301034928, 1704751344659237045424384, 1024707903945978738192408,
  1845713041273532098674950, 1537773325597851804404549, 921112213466316233770563,
  230799881159031700614198, 27146673342707658676781, 129860449546034045007387,
  2413118623451806781144496, 2408376510649948150692160, 2398910731790304599340056,
  2379969066195202409980294, 2342124397571414255635269, 2266379719866354373505731,
  2114975522752826681029686, 1812144384882903250039341, 1206519006853603313710619,
  2412400605526387016294910, 2406940348451405679739389, 2396167408816971899052539,
  2378956530942212766109175, 2340577933494679056059375, 2263820738599611635959775,
  2111108785026628977438143, 1808793166466106066213759, 1204457078798356263483135,
  2044183726778024968027646, 1702981597468646241893373, 1021756417269943603656699,
  1844535894678443208110071, 1537775619994252226256879, 921119124101677139673055,
  228443307676634084638655, 24790100180756342308735, 129860448580357363465983,
  2044046835298742809918896, 1703372365675027682818880, 1022023426497966173320728,
  1835819987842378994246022, 1537766720224567827532613, 911425971241029304858307,
  227134775361803139644982, 5100538027214652243501, 127752934931279991668251,
  2040070120512142544953854, 1662278783666841372250621, 982252533113211275031035,
  1841729971095825457024503, 1534774979050814857710575, 920864993257925012981727,
  75558274120201321344447, 23612078039593647889279, 127504382378107933046527,
  3992294174841599426046, 2734740258548187659261, 1402390278099574192123,
  2365912266783271415799, 3003462060496976863215, 28879471144567029727,
  499036798243378528191, 415863999259112570751, 249518401290580655871
]

def edge (v w : Vertex) : Bool := (rows[v.val]!).testBit w.val

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
-- Each row is checked separately so the kernel can release its reduction cache.
private def RowSpec (v : Vertex) : Prop := ∀ w : Vertex,
  edge v w = decide (3 ≤ fastEditDistance (digits v) (digits w))
instance (v : Vertex) : Decidable (RowSpec v) := inferInstanceAs (Decidable (∀ w : Vertex, _))

private theorem row0 : RowSpec 0 := by decide +kernel
private theorem row1 : RowSpec 1 := by decide +kernel
private theorem row2 : RowSpec 2 := by decide +kernel
private theorem row3 : RowSpec 3 := by decide +kernel
private theorem row4 : RowSpec 4 := by decide +kernel
private theorem row5 : RowSpec 5 := by decide +kernel
private theorem row6 : RowSpec 6 := by decide +kernel
private theorem row7 : RowSpec 7 := by decide +kernel
private theorem row8 : RowSpec 8 := by decide +kernel
private theorem row9 : RowSpec 9 := by decide +kernel
private theorem row10 : RowSpec 10 := by decide +kernel
private theorem row11 : RowSpec 11 := by decide +kernel
private theorem row12 : RowSpec 12 := by decide +kernel
private theorem row13 : RowSpec 13 := by decide +kernel
private theorem row14 : RowSpec 14 := by decide +kernel
private theorem row15 : RowSpec 15 := by decide +kernel
private theorem row16 : RowSpec 16 := by decide +kernel
private theorem row17 : RowSpec 17 := by decide +kernel
private theorem row18 : RowSpec 18 := by decide +kernel
private theorem row19 : RowSpec 19 := by decide +kernel
private theorem row20 : RowSpec 20 := by decide +kernel
private theorem row21 : RowSpec 21 := by decide +kernel
private theorem row22 : RowSpec 22 := by decide +kernel
private theorem row23 : RowSpec 23 := by decide +kernel
private theorem row24 : RowSpec 24 := by decide +kernel
private theorem row25 : RowSpec 25 := by decide +kernel
private theorem row26 : RowSpec 26 := by decide +kernel
private theorem row27 : RowSpec 27 := by decide +kernel
private theorem row28 : RowSpec 28 := by decide +kernel
private theorem row29 : RowSpec 29 := by decide +kernel
private theorem row30 : RowSpec 30 := by decide +kernel
private theorem row31 : RowSpec 31 := by decide +kernel
private theorem row32 : RowSpec 32 := by decide +kernel
private theorem row33 : RowSpec 33 := by decide +kernel
private theorem row34 : RowSpec 34 := by decide +kernel
private theorem row35 : RowSpec 35 := by decide +kernel
private theorem row36 : RowSpec 36 := by decide +kernel
private theorem row37 : RowSpec 37 := by decide +kernel
private theorem row38 : RowSpec 38 := by decide +kernel
private theorem row39 : RowSpec 39 := by decide +kernel
private theorem row40 : RowSpec 40 := by decide +kernel
private theorem row41 : RowSpec 41 := by decide +kernel
private theorem row42 : RowSpec 42 := by decide +kernel
private theorem row43 : RowSpec 43 := by decide +kernel
private theorem row44 : RowSpec 44 := by decide +kernel
private theorem row45 : RowSpec 45 := by decide +kernel
private theorem row46 : RowSpec 46 := by decide +kernel
private theorem row47 : RowSpec 47 := by decide +kernel
private theorem row48 : RowSpec 48 := by decide +kernel
private theorem row49 : RowSpec 49 := by decide +kernel
private theorem row50 : RowSpec 50 := by decide +kernel
private theorem row51 : RowSpec 51 := by decide +kernel
private theorem row52 : RowSpec 52 := by decide +kernel
private theorem row53 : RowSpec 53 := by decide +kernel
private theorem row54 : RowSpec 54 := by decide +kernel
private theorem row55 : RowSpec 55 := by decide +kernel
private theorem row56 : RowSpec 56 := by decide +kernel
private theorem row57 : RowSpec 57 := by decide +kernel
private theorem row58 : RowSpec 58 := by decide +kernel
private theorem row59 : RowSpec 59 := by decide +kernel
private theorem row60 : RowSpec 60 := by decide +kernel
private theorem row61 : RowSpec 61 := by decide +kernel
private theorem row62 : RowSpec 62 := by decide +kernel
private theorem row63 : RowSpec 63 := by decide +kernel
private theorem row64 : RowSpec 64 := by decide +kernel
private theorem row65 : RowSpec 65 := by decide +kernel
private theorem row66 : RowSpec 66 := by decide +kernel
private theorem row67 : RowSpec 67 := by decide +kernel
private theorem row68 : RowSpec 68 := by decide +kernel
private theorem row69 : RowSpec 69 := by decide +kernel
private theorem row70 : RowSpec 70 := by decide +kernel
private theorem row71 : RowSpec 71 := by decide +kernel
private theorem row72 : RowSpec 72 := by decide +kernel
private theorem row73 : RowSpec 73 := by decide +kernel
private theorem row74 : RowSpec 74 := by decide +kernel
private theorem row75 : RowSpec 75 := by decide +kernel
private theorem row76 : RowSpec 76 := by decide +kernel
private theorem row77 : RowSpec 77 := by decide +kernel
private theorem row78 : RowSpec 78 := by decide +kernel
private theorem row79 : RowSpec 79 := by decide +kernel
private theorem row80 : RowSpec 80 := by decide +kernel

private theorem allRows : (v : Vertex) → RowSpec v
  | ⟨0, _⟩ => row0
  | ⟨1, _⟩ => row1
  | ⟨2, _⟩ => row2
  | ⟨3, _⟩ => row3
  | ⟨4, _⟩ => row4
  | ⟨5, _⟩ => row5
  | ⟨6, _⟩ => row6
  | ⟨7, _⟩ => row7
  | ⟨8, _⟩ => row8
  | ⟨9, _⟩ => row9
  | ⟨10, _⟩ => row10
  | ⟨11, _⟩ => row11
  | ⟨12, _⟩ => row12
  | ⟨13, _⟩ => row13
  | ⟨14, _⟩ => row14
  | ⟨15, _⟩ => row15
  | ⟨16, _⟩ => row16
  | ⟨17, _⟩ => row17
  | ⟨18, _⟩ => row18
  | ⟨19, _⟩ => row19
  | ⟨20, _⟩ => row20
  | ⟨21, _⟩ => row21
  | ⟨22, _⟩ => row22
  | ⟨23, _⟩ => row23
  | ⟨24, _⟩ => row24
  | ⟨25, _⟩ => row25
  | ⟨26, _⟩ => row26
  | ⟨27, _⟩ => row27
  | ⟨28, _⟩ => row28
  | ⟨29, _⟩ => row29
  | ⟨30, _⟩ => row30
  | ⟨31, _⟩ => row31
  | ⟨32, _⟩ => row32
  | ⟨33, _⟩ => row33
  | ⟨34, _⟩ => row34
  | ⟨35, _⟩ => row35
  | ⟨36, _⟩ => row36
  | ⟨37, _⟩ => row37
  | ⟨38, _⟩ => row38
  | ⟨39, _⟩ => row39
  | ⟨40, _⟩ => row40
  | ⟨41, _⟩ => row41
  | ⟨42, _⟩ => row42
  | ⟨43, _⟩ => row43
  | ⟨44, _⟩ => row44
  | ⟨45, _⟩ => row45
  | ⟨46, _⟩ => row46
  | ⟨47, _⟩ => row47
  | ⟨48, _⟩ => row48
  | ⟨49, _⟩ => row49
  | ⟨50, _⟩ => row50
  | ⟨51, _⟩ => row51
  | ⟨52, _⟩ => row52
  | ⟨53, _⟩ => row53
  | ⟨54, _⟩ => row54
  | ⟨55, _⟩ => row55
  | ⟨56, _⟩ => row56
  | ⟨57, _⟩ => row57
  | ⟨58, _⟩ => row58
  | ⟨59, _⟩ => row59
  | ⟨60, _⟩ => row60
  | ⟨61, _⟩ => row61
  | ⟨62, _⟩ => row62
  | ⟨63, _⟩ => row63
  | ⟨64, _⟩ => row64
  | ⟨65, _⟩ => row65
  | ⟨66, _⟩ => row66
  | ⟨67, _⟩ => row67
  | ⟨68, _⟩ => row68
  | ⟨69, _⟩ => row69
  | ⟨70, _⟩ => row70
  | ⟨71, _⟩ => row71
  | ⟨72, _⟩ => row72
  | ⟨73, _⟩ => row73
  | ⟨74, _⟩ => row74
  | ⟨75, _⟩ => row75
  | ⟨76, _⟩ => row76
  | ⟨77, _⟩ => row77
  | ⟨78, _⟩ => row78
  | ⟨79, _⟩ => row79
  | ⟨80, _⟩ => row80
  | ⟨n+81, hn⟩ => by omega

theorem edge_spec (v w : Vertex) :
    edge v w = decide (3 ≤ editDistance (digits v) (digits w)) := by
  simpa only [fastEditDistance_eq] using allRows v w

private theorem edge_sym (v w : Vertex) : edge v w = edge w v := by
  simp only [edge_spec, editDistance_comm (digits v) (digits w)]

private theorem edge_irrefl (v : Vertex) : edge v v = false := by
  simp [edge_spec]

private def suffix (i : Nat) := (List.finRange 81).drop i

private theorem skipPivot {n : Nat} {v : Vertex} {tail : List Vertex}
    (h : Search.containsClique edge n 7 (tail.filter (edge v)) = false)
    (t : Search.containsClique edge n 8 tail = false) :
    Search.containsClique edge (n+1) 8 (v :: tail) = false := by
  simp [Search.containsClique, h, t]

private theorem endSuffix : Search.containsClique edge 7 8 (suffix 74) = false := by decide +kernel

private theorem yes73 : Search.containsClique edge 7 7 ((suffix 74).filter (edge 73)) = false := by decide +kernel
private theorem no73 : Search.containsClique edge 8 8 (suffix 73) = false := skipPivot yes73 endSuffix
private theorem yes72 : Search.containsClique edge 8 7 ((suffix 73).filter (edge 72)) = false := by decide +kernel
private theorem no72 : Search.containsClique edge 9 8 (suffix 72) = false := skipPivot yes72 no73
private theorem yes71 : Search.containsClique edge 9 7 ((suffix 72).filter (edge 71)) = false := by decide +kernel
private theorem no71 : Search.containsClique edge 10 8 (suffix 71) = false := skipPivot yes71 no72
private theorem yes70 : Search.containsClique edge 10 7 ((suffix 71).filter (edge 70)) = false := by decide +kernel
private theorem no70 : Search.containsClique edge 11 8 (suffix 70) = false := skipPivot yes70 no71
private theorem yes69 : Search.containsClique edge 11 7 ((suffix 70).filter (edge 69)) = false := by decide +kernel
private theorem no69 : Search.containsClique edge 12 8 (suffix 69) = false := skipPivot yes69 no70
private theorem yes68 : Search.containsClique edge 12 7 ((suffix 69).filter (edge 68)) = false := by decide +kernel
private theorem no68 : Search.containsClique edge 13 8 (suffix 68) = false := skipPivot yes68 no69
private theorem yes67 : Search.containsClique edge 13 7 ((suffix 68).filter (edge 67)) = false := by decide +kernel
private theorem no67 : Search.containsClique edge 14 8 (suffix 67) = false := skipPivot yes67 no68
private theorem yes66 : Search.containsClique edge 14 7 ((suffix 67).filter (edge 66)) = false := by decide +kernel
private theorem no66 : Search.containsClique edge 15 8 (suffix 66) = false := skipPivot yes66 no67
private theorem yes65 : Search.containsClique edge 15 7 ((suffix 66).filter (edge 65)) = false := by decide +kernel
private theorem no65 : Search.containsClique edge 16 8 (suffix 65) = false := skipPivot yes65 no66
private theorem yes64 : Search.containsClique edge 16 7 ((suffix 65).filter (edge 64)) = false := by decide +kernel
private theorem no64 : Search.containsClique edge 17 8 (suffix 64) = false := skipPivot yes64 no65
private theorem yes63 : Search.containsClique edge 17 7 ((suffix 64).filter (edge 63)) = false := by decide +kernel
private theorem no63 : Search.containsClique edge 18 8 (suffix 63) = false := skipPivot yes63 no64
private theorem yes62 : Search.containsClique edge 18 7 ((suffix 63).filter (edge 62)) = false := by decide +kernel
private theorem no62 : Search.containsClique edge 19 8 (suffix 62) = false := skipPivot yes62 no63
private theorem yes61 : Search.containsClique edge 19 7 ((suffix 62).filter (edge 61)) = false := by decide +kernel
private theorem no61 : Search.containsClique edge 20 8 (suffix 61) = false := skipPivot yes61 no62
private theorem yes60 : Search.containsClique edge 20 7 ((suffix 61).filter (edge 60)) = false := by decide +kernel
private theorem no60 : Search.containsClique edge 21 8 (suffix 60) = false := skipPivot yes60 no61
private theorem yes59 : Search.containsClique edge 21 7 ((suffix 60).filter (edge 59)) = false := by decide +kernel
private theorem no59 : Search.containsClique edge 22 8 (suffix 59) = false := skipPivot yes59 no60
private theorem yes58 : Search.containsClique edge 22 7 ((suffix 59).filter (edge 58)) = false := by decide +kernel
private theorem no58 : Search.containsClique edge 23 8 (suffix 58) = false := skipPivot yes58 no59
private theorem yes57 : Search.containsClique edge 23 7 ((suffix 58).filter (edge 57)) = false := by decide +kernel
private theorem no57 : Search.containsClique edge 24 8 (suffix 57) = false := skipPivot yes57 no58
private theorem yes56 : Search.containsClique edge 24 7 ((suffix 57).filter (edge 56)) = false := by decide +kernel
private theorem no56 : Search.containsClique edge 25 8 (suffix 56) = false := skipPivot yes56 no57
private theorem yes55 : Search.containsClique edge 25 7 ((suffix 56).filter (edge 55)) = false := by decide +kernel
private theorem no55 : Search.containsClique edge 26 8 (suffix 55) = false := skipPivot yes55 no56
private theorem yes54 : Search.containsClique edge 26 7 ((suffix 55).filter (edge 54)) = false := by decide +kernel
private theorem no54 : Search.containsClique edge 27 8 (suffix 54) = false := skipPivot yes54 no55
private theorem yes53 : Search.containsClique edge 27 7 ((suffix 54).filter (edge 53)) = false := by decide +kernel
private theorem no53 : Search.containsClique edge 28 8 (suffix 53) = false := skipPivot yes53 no54
private theorem yes52 : Search.containsClique edge 28 7 ((suffix 53).filter (edge 52)) = false := by decide +kernel
private theorem no52 : Search.containsClique edge 29 8 (suffix 52) = false := skipPivot yes52 no53
private theorem yes51 : Search.containsClique edge 29 7 ((suffix 52).filter (edge 51)) = false := by decide +kernel
private theorem no51 : Search.containsClique edge 30 8 (suffix 51) = false := skipPivot yes51 no52
private theorem yes50 : Search.containsClique edge 30 7 ((suffix 51).filter (edge 50)) = false := by decide +kernel
private theorem no50 : Search.containsClique edge 31 8 (suffix 50) = false := skipPivot yes50 no51
private theorem yes49 : Search.containsClique edge 31 7 ((suffix 50).filter (edge 49)) = false := by decide +kernel
private theorem no49 : Search.containsClique edge 32 8 (suffix 49) = false := skipPivot yes49 no50
private theorem yes48 : Search.containsClique edge 32 7 ((suffix 49).filter (edge 48)) = false := by decide +kernel
private theorem no48 : Search.containsClique edge 33 8 (suffix 48) = false := skipPivot yes48 no49
private theorem yes47 : Search.containsClique edge 33 7 ((suffix 48).filter (edge 47)) = false := by decide +kernel
private theorem no47 : Search.containsClique edge 34 8 (suffix 47) = false := skipPivot yes47 no48
private theorem yes46 : Search.containsClique edge 34 7 ((suffix 47).filter (edge 46)) = false := by decide +kernel
private theorem no46 : Search.containsClique edge 35 8 (suffix 46) = false := skipPivot yes46 no47
private theorem yes45 : Search.containsClique edge 35 7 ((suffix 46).filter (edge 45)) = false := by decide +kernel
private theorem no45 : Search.containsClique edge 36 8 (suffix 45) = false := skipPivot yes45 no46
private theorem yes44 : Search.containsClique edge 36 7 ((suffix 45).filter (edge 44)) = false := by decide +kernel
private theorem no44 : Search.containsClique edge 37 8 (suffix 44) = false := skipPivot yes44 no45
private theorem yes43 : Search.containsClique edge 37 7 ((suffix 44).filter (edge 43)) = false := by decide +kernel
private theorem no43 : Search.containsClique edge 38 8 (suffix 43) = false := skipPivot yes43 no44
private theorem yes42 : Search.containsClique edge 38 7 ((suffix 43).filter (edge 42)) = false := by decide +kernel
private theorem no42 : Search.containsClique edge 39 8 (suffix 42) = false := skipPivot yes42 no43
private theorem yes41 : Search.containsClique edge 39 7 ((suffix 42).filter (edge 41)) = false := by decide +kernel
private theorem no41 : Search.containsClique edge 40 8 (suffix 41) = false := skipPivot yes41 no42
private theorem yes40 : Search.containsClique edge 40 7 ((suffix 41).filter (edge 40)) = false := by decide +kernel
private theorem no40 : Search.containsClique edge 41 8 (suffix 40) = false := skipPivot yes40 no41
private theorem yes39 : Search.containsClique edge 41 7 ((suffix 40).filter (edge 39)) = false := by decide +kernel
private theorem no39 : Search.containsClique edge 42 8 (suffix 39) = false := skipPivot yes39 no40
private theorem yes38 : Search.containsClique edge 42 7 ((suffix 39).filter (edge 38)) = false := by decide +kernel
private theorem no38 : Search.containsClique edge 43 8 (suffix 38) = false := skipPivot yes38 no39
private theorem yes37 : Search.containsClique edge 43 7 ((suffix 38).filter (edge 37)) = false := by decide +kernel
private theorem no37 : Search.containsClique edge 44 8 (suffix 37) = false := skipPivot yes37 no38
private theorem yes36 : Search.containsClique edge 44 7 ((suffix 37).filter (edge 36)) = false := by decide +kernel
private theorem no36 : Search.containsClique edge 45 8 (suffix 36) = false := skipPivot yes36 no37
private theorem yes35 : Search.containsClique edge 45 7 ((suffix 36).filter (edge 35)) = false := by decide +kernel
private theorem no35 : Search.containsClique edge 46 8 (suffix 35) = false := skipPivot yes35 no36
private theorem yes34 : Search.containsClique edge 46 7 ((suffix 35).filter (edge 34)) = false := by decide +kernel
private theorem no34 : Search.containsClique edge 47 8 (suffix 34) = false := skipPivot yes34 no35
private theorem yes33 : Search.containsClique edge 47 7 ((suffix 34).filter (edge 33)) = false := by decide +kernel
private theorem no33 : Search.containsClique edge 48 8 (suffix 33) = false := skipPivot yes33 no34
private theorem yes32 : Search.containsClique edge 48 7 ((suffix 33).filter (edge 32)) = false := by decide +kernel
private theorem no32 : Search.containsClique edge 49 8 (suffix 32) = false := skipPivot yes32 no33
private theorem yes31 : Search.containsClique edge 49 7 ((suffix 32).filter (edge 31)) = false := by decide +kernel
private theorem no31 : Search.containsClique edge 50 8 (suffix 31) = false := skipPivot yes31 no32
private theorem yes30 : Search.containsClique edge 50 7 ((suffix 31).filter (edge 30)) = false := by decide +kernel
private theorem no30 : Search.containsClique edge 51 8 (suffix 30) = false := skipPivot yes30 no31
private theorem yes29 : Search.containsClique edge 51 7 ((suffix 30).filter (edge 29)) = false := by decide +kernel
private theorem no29 : Search.containsClique edge 52 8 (suffix 29) = false := skipPivot yes29 no30
private theorem yes28 : Search.containsClique edge 52 7 ((suffix 29).filter (edge 28)) = false := by decide +kernel
private theorem no28 : Search.containsClique edge 53 8 (suffix 28) = false := skipPivot yes28 no29
private theorem yes27 : Search.containsClique edge 53 7 ((suffix 28).filter (edge 27)) = false := by decide +kernel
private theorem no27 : Search.containsClique edge 54 8 (suffix 27) = false := skipPivot yes27 no28
private theorem yes26 : Search.containsClique edge 54 7 ((suffix 27).filter (edge 26)) = false := by decide +kernel
private theorem no26 : Search.containsClique edge 55 8 (suffix 26) = false := skipPivot yes26 no27
private theorem yes25 : Search.containsClique edge 55 7 ((suffix 26).filter (edge 25)) = false := by decide +kernel
private theorem no25 : Search.containsClique edge 56 8 (suffix 25) = false := skipPivot yes25 no26
private theorem yes24 : Search.containsClique edge 56 7 ((suffix 25).filter (edge 24)) = false := by decide +kernel
private theorem no24 : Search.containsClique edge 57 8 (suffix 24) = false := skipPivot yes24 no25
private theorem yes23 : Search.containsClique edge 57 7 ((suffix 24).filter (edge 23)) = false := by decide +kernel
private theorem no23 : Search.containsClique edge 58 8 (suffix 23) = false := skipPivot yes23 no24
private theorem yes22 : Search.containsClique edge 58 7 ((suffix 23).filter (edge 22)) = false := by decide +kernel
private theorem no22 : Search.containsClique edge 59 8 (suffix 22) = false := skipPivot yes22 no23
private theorem yes21 : Search.containsClique edge 59 7 ((suffix 22).filter (edge 21)) = false := by decide +kernel
private theorem no21 : Search.containsClique edge 60 8 (suffix 21) = false := skipPivot yes21 no22
private theorem yes20 : Search.containsClique edge 60 7 ((suffix 21).filter (edge 20)) = false := by decide +kernel
private theorem no20 : Search.containsClique edge 61 8 (suffix 20) = false := skipPivot yes20 no21
private theorem yes19 : Search.containsClique edge 61 7 ((suffix 20).filter (edge 19)) = false := by decide +kernel
private theorem no19 : Search.containsClique edge 62 8 (suffix 19) = false := skipPivot yes19 no20
private theorem yes18 : Search.containsClique edge 62 7 ((suffix 19).filter (edge 18)) = false := by decide +kernel
private theorem no18 : Search.containsClique edge 63 8 (suffix 18) = false := skipPivot yes18 no19
private theorem yes17 : Search.containsClique edge 63 7 ((suffix 18).filter (edge 17)) = false := by decide +kernel
private theorem no17 : Search.containsClique edge 64 8 (suffix 17) = false := skipPivot yes17 no18
private theorem yes16 : Search.containsClique edge 64 7 ((suffix 17).filter (edge 16)) = false := by decide +kernel
private theorem no16 : Search.containsClique edge 65 8 (suffix 16) = false := skipPivot yes16 no17
private theorem yes15 : Search.containsClique edge 65 7 ((suffix 16).filter (edge 15)) = false := by decide +kernel
private theorem no15 : Search.containsClique edge 66 8 (suffix 15) = false := skipPivot yes15 no16
private theorem yes14 : Search.containsClique edge 66 7 ((suffix 15).filter (edge 14)) = false := by decide +kernel
private theorem no14 : Search.containsClique edge 67 8 (suffix 14) = false := skipPivot yes14 no15
private theorem yes13 : Search.containsClique edge 67 7 ((suffix 14).filter (edge 13)) = false := by decide +kernel
private theorem no13 : Search.containsClique edge 68 8 (suffix 13) = false := skipPivot yes13 no14
private theorem yes12 : Search.containsClique edge 68 7 ((suffix 13).filter (edge 12)) = false := by decide +kernel
private theorem no12 : Search.containsClique edge 69 8 (suffix 12) = false := skipPivot yes12 no13
private theorem yes11 : Search.containsClique edge 69 7 ((suffix 12).filter (edge 11)) = false := by decide +kernel
private theorem no11 : Search.containsClique edge 70 8 (suffix 11) = false := skipPivot yes11 no12
private theorem yes10 : Search.containsClique edge 70 7 ((suffix 11).filter (edge 10)) = false := by decide +kernel
private theorem no10 : Search.containsClique edge 71 8 (suffix 10) = false := skipPivot yes10 no11
private theorem yes9 : Search.containsClique edge 71 7 ((suffix 10).filter (edge 9)) = false := by decide +kernel
private theorem no9 : Search.containsClique edge 72 8 (suffix 9) = false := skipPivot yes9 no10
private theorem yes8 : Search.containsClique edge 72 7 ((suffix 9).filter (edge 8)) = false := by decide +kernel
private theorem no8 : Search.containsClique edge 73 8 (suffix 8) = false := skipPivot yes8 no9
private theorem yes7 : Search.containsClique edge 73 7 ((suffix 8).filter (edge 7)) = false := by decide +kernel
private theorem no7 : Search.containsClique edge 74 8 (suffix 7) = false := skipPivot yes7 no8
private theorem yes6 : Search.containsClique edge 74 7 ((suffix 7).filter (edge 6)) = false := by decide +kernel
private theorem no6 : Search.containsClique edge 75 8 (suffix 6) = false := skipPivot yes6 no7
private theorem yes5 : Search.containsClique edge 75 7 ((suffix 6).filter (edge 5)) = false := by decide +kernel
private theorem no5 : Search.containsClique edge 76 8 (suffix 5) = false := skipPivot yes5 no6
private theorem yes4 : Search.containsClique edge 76 7 ((suffix 5).filter (edge 4)) = false := by decide +kernel
private theorem no4 : Search.containsClique edge 77 8 (suffix 4) = false := skipPivot yes4 no5
private theorem yes3 : Search.containsClique edge 77 7 ((suffix 4).filter (edge 3)) = false := by decide +kernel
private theorem no3 : Search.containsClique edge 78 8 (suffix 3) = false := skipPivot yes3 no4
private theorem yes2 : Search.containsClique edge 78 7 ((suffix 3).filter (edge 2)) = false := by decide +kernel
private theorem no2 : Search.containsClique edge 79 8 (suffix 2) = false := skipPivot yes2 no3
private theorem yes1 : Search.containsClique edge 79 7 ((suffix 2).filter (edge 1)) = false := by decide +kernel
private theorem no1 : Search.containsClique edge 80 8 (suffix 1) = false := skipPivot yes1 no2
private theorem yes0 : Search.containsClique edge 80 7 ((suffix 1).filter (edge 0)) = false := by decide +kernel
private theorem no0 : Search.containsClique edge 81 8 (suffix 0) = false := skipPivot yes0 no1

/-- Complete branch search on the 81 four-letter words, kernel checked. -/
theorem noEight : Search.containsClique edge 81 8 (List.finRange 81) = false := no0

theorem upper (c : List Vertex)
    (hc : c.Pairwise (fun x y => 3 ≤ editDistance (digits x) (digits y))) :
    c.length ≤ 7 := by
  apply Search.upper_of_search_false edge (fun {a b} h => (edge_sym a b) ▸ h)
    edge_irrefl (List.finRange 81) 7
  · simpa only [List.length_finRange] using noEight
  · exact hc.imp (fun {a b} h => (edge_spec a b).trans (decide_eq_true h))
  · simp

theorem existsSeven : ∃ c : List Vertex, c.length = 7 ∧
    c.Pairwise (fun x y => 3 ≤ editDistance (digits x) (digits y)) := by
  refine ⟨[1, 12, 26, 33, 49, 59, 72], ?_⟩
  decide +kernel

end EditCode.Four

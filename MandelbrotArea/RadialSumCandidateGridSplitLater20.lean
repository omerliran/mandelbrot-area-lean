module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater20

/-!
# Individual orders in the later range, group 20
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater20
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717)
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084) 1034776 := by
  have q := later_sound
  exact (((((project (u:=26781) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=9336) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=966) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=13693) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=6941) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=23411) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=3360) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=483486) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=7761) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=7920) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=4837) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=2573) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=126238) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=2171) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=7123) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=1854) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=48986) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=2810) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=78562) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=2967) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=3456) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=31496) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=1128) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=82362) (Blocks.order 3) q check23 (by decide +kernel)).append
              (project (u:=2795) (Blocks.order 3) q check24 (by decide +kernel))))).append
        (((project (u:=11727) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=7139) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=8992) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=14463) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=7418) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=614) (Blocks.order 3) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 3) (selected q check31))).append
          ((skip_packet (Blocks.order 3) (selected q check32)).append
            ((skip_packet (Blocks.order 3) (selected q check33)).append
              (skip_packet (Blocks.order 3) (selected q check34))))).append
        (((project (u:=29) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check36)).append
              (skip_packet (Blocks.order 3) (selected q check37)))).append
          ((project (u:=298) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=866) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=217) (Blocks.order 3) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717)
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084) 487044 := by
  have q := later_sound
  exact (((((project (u:=1767) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=3574) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=585) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2045) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=6520) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2708) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=664) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=683) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=42943) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=1980) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=615) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=8199) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=7199) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=909) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=1180) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=13828) (Blocks.order 4) q check15 (by decide +kernel)).append
            (project (u:=4140) (Blocks.order 4) q check16 (by decide +kernel))).append
          ((project (u:=394) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=10515) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=1514) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=6508) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=1440) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=7213) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=7900) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=4474) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=6202) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=1158) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=2017) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1140) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=421) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=10609) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=3334) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=32273) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=5290) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=2587) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=11141) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=4439) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=228398) (Blocks.order 4) q check37 (by decide +kernel)))).append
          ((project (u:=8013) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1991) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=28534) (Blocks.order 4) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717)
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084) 121791 := by
  have q := later_sound
  exact (((((project (u:=521) (Blocks.order 5) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check1))).append
          ((project (u:=524) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1514) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=765) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=512) (Blocks.order 5) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check6))).append
          ((project (u:=1950) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=4121) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=134) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=14908) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=653) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=1129) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=1262) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=362) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=910) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=577) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=3246) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=914) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=662) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=1397) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=621) (Blocks.order 5) q check21 (by decide +kernel))).append
          ((project (u:=873) (Blocks.order 5) q check22 (by decide +kernel)).append
            ((project (u:=1425) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=29963) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=938) (Blocks.order 5) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check26))).append
          ((project (u:=207) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=2441) (Blocks.order 5) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check29)))))).append
      ((((project (u:=2328) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=16090) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=334) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((project (u:=1054) (Blocks.order 5) q check33 (by decide +kernel)).append
              (project (u:=413) (Blocks.order 5) q check34 (by decide +kernel))))).append
        (((project (u:=3497) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=14267) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=588) (Blocks.order 5) q check37 (by decide +kernel)))).append
          ((project (u:=997) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=9694) (Blocks.order 5) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check40)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717)
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084) 170270 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=751) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=77941) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=107) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=178) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (project (u:=330) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=373) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=526) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=124) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=1164) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=18) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=104) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check13)).append
              (skip_packet (Blocks.order 6) (selected q check14))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            (skip_packet (Blocks.order 6) (selected q check16))).append
          ((project (u:=199) (Blocks.order 6) q check17 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check18)).append
              (skip_packet (Blocks.order 6) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check20)).append
            (skip_packet (Blocks.order 6) (selected q check21))).append
          ((project (u:=959) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=31) (Blocks.order 6) q check23 (by decide +kernel)).append
              (project (u:=3117) (Blocks.order 6) q check24 (by decide +kernel))))).append
        (((project (u:=630) (Blocks.order 6) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check26))).append
          ((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=652) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))))).append
      ((((project (u:=848) (Blocks.order 6) q check30 (by decide +kernel)).append
            (project (u:=1010) (Blocks.order 6) q check31 (by decide +kernel))).append
          ((project (u:=184) (Blocks.order 6) q check32 (by decide +kernel)).append
            ((project (u:=1018) (Blocks.order 6) q check33 (by decide +kernel)).append
              (project (u:=74569) (Blocks.order 6) q check34 (by decide +kernel))))).append
        (((project (u:=822) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=1417) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=1551) (Blocks.order 6) q check37 (by decide +kernel)))).append
          ((project (u:=1049) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=598) (Blocks.order 6) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check40)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717)
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084) 28921 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (project (u:=211) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=7275) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (project (u:=66) (Blocks.order 7) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((project (u:=4315) (Blocks.order 7) q check15 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check16))).append
          ((skip_packet (Blocks.order 7) (selected q check17)).append
            ((skip_packet (Blocks.order 7) (selected q check18)).append
              (skip_packet (Blocks.order 7) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check20)).append
            (skip_packet (Blocks.order 7) (selected q check21))).append
          ((skip_packet (Blocks.order 7) (selected q check22)).append
            ((project (u:=263) (Blocks.order 7) q check23 (by decide +kernel)).append
              (project (u:=271) (Blocks.order 7) q check24 (by decide +kernel))))).append
        (((project (u:=144) (Blocks.order 7) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check26))).append
          ((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))))).append
      ((((project (u:=4159) (Blocks.order 7) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check31))).append
          ((skip_packet (Blocks.order 7) (selected q check32)).append
            ((project (u:=4082) (Blocks.order 7) q check33 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check34))))).append
        (((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (project (u:=3357) (Blocks.order 7) q check37 (by decide +kernel)))).append
          ((project (u:=4778) (Blocks.order 7) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717)
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084) 4824 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((project (u:=1010) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (project (u:=291) (Blocks.order 8) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((project (u:=339) (Blocks.order 8) q check15 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check16))).append
          ((skip_packet (Blocks.order 8) (selected q check17)).append
            ((skip_packet (Blocks.order 8) (selected q check18)).append
              (skip_packet (Blocks.order 8) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check20)).append
            (skip_packet (Blocks.order 8) (selected q check21))).append
          ((skip_packet (Blocks.order 8) (selected q check22)).append
            ((skip_packet (Blocks.order 8) (selected q check23)).append
              (skip_packet (Blocks.order 8) (selected q check24))))).append
        (((skip_packet (Blocks.order 8) (selected q check25)).append
            (project (u:=273) (Blocks.order 8) q check26 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))))).append
      ((((project (u:=232) (Blocks.order 8) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check31))).append
          ((project (u:=592) (Blocks.order 8) q check32 (by decide +kernel)).append
            ((project (u:=423) (Blocks.order 8) q check33 (by decide +kernel)).append
              (project (u:=347) (Blocks.order 8) q check34 (by decide +kernel))))).append
        (((project (u:=212) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((project (u:=334) (Blocks.order 8) q check36 (by decide +kernel)).append
              (project (u:=170) (Blocks.order 8) q check37 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check38)).append
            ((project (u:=601) (Blocks.order 8) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check40)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater20

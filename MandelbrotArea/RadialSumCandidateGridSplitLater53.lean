module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater53

/-!
# Individual orders in the later range, group 53
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater53
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510 815329 := by
  have q := later_sound
  exact (((((project (u:=3069) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3024) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=64996) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=140971) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=2979) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=5745) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=1902) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=3382) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=8075) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=70725) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=67134) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=2906) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=6082) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=2106) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=3616) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=23861) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=5288) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=37344) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=2122) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=6119) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=9992) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=351) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=5872) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=14669) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=3796) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=5530) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=7093) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=328) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=1955) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=3590) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=8848) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=232107) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=524) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=7181) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=5836) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=1481) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=9888) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=11745) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=1226) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=2194) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=6852) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=553) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=9594) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=2634) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=44) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510 350578 := by
  have q := later_sound
  exact (((((project (u:=419) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=474) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=6163) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=7942) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=4124) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=600) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=98) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=12800) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1347) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=7714) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=578) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=7138) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=523) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=1353) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=2200) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1499) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=2951) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=2066) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=2089) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=15931) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=106446) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=3480) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=10426) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1521) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1327) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=619) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=2618) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=14664) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=738) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1928) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=1610) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=4119) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=14061) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=75998) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=1421) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=3009) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=1207) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=984) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=9701) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=5546) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=5241) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=4130) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=192) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=1458) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=125) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510 71789 := by
  have q := later_sound
  exact (((((project (u:=825) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=229) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=823) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1369) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1468) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=547) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=7403) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=1712) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=310) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=618) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=603) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=610) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=133) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=749) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=279) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=1193) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=474) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=573) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=279) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=1684) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=136) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=10832) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=752) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=7421) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=117) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=814) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=1138) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=4950) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=753) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=93) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=1025) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=997) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=2920) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=589) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=2078) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=1525) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=183) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=990) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=1330) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=59) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=399) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=171) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=6746) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=3890) (Blocks.order 5) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510 70944 := by
  have q := later_sound
  exact (((((project (u:=30) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=179) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=46) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=735) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=113) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=4465) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=248) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=21) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=37692) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=714) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check14)).append
              (project (u:=93) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((skip_packet (Blocks.order 6) (selected q check17)).append
              (project (u:=405) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=648) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (project (u:=1099) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=93) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=97) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=787) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=183) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=267) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=340) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=18904) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=167) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=329) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=425) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=171) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=504) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=84) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=436) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=87) (Blocks.order 6) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check38))))).append
        (((project (u:=296) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=446) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=109) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=557) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=174) (Blocks.order 6) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510 17238 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=389) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=54) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=3360) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=2038) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=33) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((project (u:=1328) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (project (u:=975) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((project (u:=2289) (Blocks.order 7) q check31 (by decide +kernel)).append
              (project (u:=49) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((project (u:=339) (Blocks.order 7) q check34 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((project (u:=1394) (Blocks.order 7) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (skip_packet (Blocks.order 7) (selected q check38))))).append
        (((project (u:=1771) (Blocks.order 7) q check39 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (project (u:=2083) (Blocks.order 7) q check41 (by decide +kernel)))).append
          ((project (u:=1136) (Blocks.order 7) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check43)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510 3190 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=153) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=115) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (project (u:=476) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((project (u:=303) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=141) (Blocks.order 8) q check20 (by decide +kernel)).append
              (project (u:=128) (Blocks.order 8) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (project (u:=75) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((project (u:=97) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((project (u:=141) (Blocks.order 8) q check28 (by decide +kernel)).append
              (project (u:=140) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((project (u:=216) (Blocks.order 8) q check31 (by decide +kernel)).append
              (project (u:=90) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (project (u:=107) (Blocks.order 8) q check35 (by decide +kernel)))).append
          ((project (u:=105) (Blocks.order 8) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((project (u:=100) (Blocks.order 8) q check39 (by decide +kernel)).append
            ((project (u:=97) (Blocks.order 8) q check40 (by decide +kernel)).append
              (project (u:=217) (Blocks.order 8) q check41 (by decide +kernel)))).append
          ((project (u:=140) (Blocks.order 8) q check42 (by decide +kernel)).append
            ((project (u:=349) (Blocks.order 8) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater53

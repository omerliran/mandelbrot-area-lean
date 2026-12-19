module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater9

/-!
# Individual orders in the later range, group 9
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater9
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247)
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979) 515517 := by
  have q := later_sound
  exact (((((project (u:=2533) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=10081) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4751) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=4078) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=125080) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=5358) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=2866) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=67293) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=2878) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=3050) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=16628) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=12513) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=22249) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=405) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=745) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=18631) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=17736) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=88541) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=8627) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=60299) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=8675) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=8912) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=2238) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=8389) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=141) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=22) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=1653) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=2402) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check28)).append
              (skip_packet (Blocks.order 3) (selected q check29)))).append
          ((skip_packet (Blocks.order 3) (selected q check30)).append
            ((project (u:=1370) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=111) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=1364) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=1320) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=668) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=1028) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=1128) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=636) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=619) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=291) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=87) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=109) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=12) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247)
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979) 711564 := by
  have q := later_sound
  exact (((((project (u:=957) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=23704) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=2285) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=441) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=11517) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=854) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=4761) (Blocks.order 4) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check7)))).append
          ((project (u:=2719) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=3762) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1865) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1771) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=3078) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=12465) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1965) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1376) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1161) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=5871) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1758) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=12929) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=1370) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=908) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=6071) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=2465) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=409) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=233352) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=34934) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=2990) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=989) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=9913) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=4424) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=12101) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=2152) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1437) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=615) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=737) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=5399) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=30979) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=10735) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1614) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=38237) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=5144) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=2057) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=207293) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247)
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979) 1467933 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 5) (selected q check0)).append
            (project (u:=1567) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1395) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=14120) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1034) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=674) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=1666) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=695) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=562) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=301) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=2191) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=58) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=23883) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=724) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=713) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=590) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=551) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=1175) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=369) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=2273) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=19105) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=481) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=26193) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=15823) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=2616) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=4058) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=207) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=1017) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=3160) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=564) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=3834) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=1292920) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=2120) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=14981) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=1126) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=3151) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=721) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=1898) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=13046) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=154) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=2714) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=196) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=2418) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=889) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247)
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979) 174364 := by
  have q := later_sound
  exact (((((project (u:=218) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=386) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=1132) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=119) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((project (u:=340) (Blocks.order 6) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (project (u:=206) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check11)).append
            (project (u:=1095) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=1557) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=2405) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=34) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=1949) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=306) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=1477) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=1710) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=69) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=1707) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=1440) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=1767) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=1161) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=75093) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=1603) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=245) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=1390) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=1077) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=326) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=263) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=1119) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=67567) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=974) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=1148) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=197) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=233) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=655) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=1303) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=222) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check41)).append
            ((project (u:=1138) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=733) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247)
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979) 40473 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=64) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=62) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((project (u:=60) (Blocks.order 7) q check6 (by decide +kernel)).append
              (project (u:=4886) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=217) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=312) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((project (u:=259) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=235) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((project (u:=259) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((project (u:=76) (Blocks.order 7) q check17 (by decide +kernel)).append
              (project (u:=221) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((project (u:=313) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((project (u:=157) (Blocks.order 7) q check20 (by decide +kernel)).append
              (project (u:=209) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((project (u:=186) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=138) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=3705) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=123) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=5013) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((project (u:=5621) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=98) (Blocks.order 7) q check28 (by decide +kernel)).append
              (project (u:=55) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((project (u:=77) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=143) (Blocks.order 7) q check31 (by decide +kernel)).append
              (project (u:=59) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((project (u:=3730) (Blocks.order 7) q check33 (by decide +kernel)).append
            (project (u:=4809) (Blocks.order 7) q check34 (by decide +kernel))).append
          ((project (u:=110) (Blocks.order 7) q check35 (by decide +kernel)).append
            ((project (u:=63) (Blocks.order 7) q check36 (by decide +kernel)).append
              (project (u:=70) (Blocks.order 7) q check37 (by decide +kernel))))).append
        (((project (u:=59) (Blocks.order 7) q check38 (by decide +kernel)).append
            ((project (u:=92) (Blocks.order 7) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((project (u:=8874) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (project (u:=118) (Blocks.order 7) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247)
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979) 6914 := by
  have q := later_sound
  exact (((((project (u:=252) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=484) (Blocks.order 8) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=304) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((project (u:=813) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((project (u:=273) (Blocks.order 8) q check25 (by decide +kernel)).append
              (project (u:=420) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((project (u:=272) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((project (u:=707) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((project (u:=667) (Blocks.order 8) q check31 (by decide +kernel)).append
              (project (u:=320) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((project (u:=179) (Blocks.order 8) q check33 (by decide +kernel)).append
            (project (u:=194) (Blocks.order 8) q check34 (by decide +kernel))).append
          ((project (u:=550) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (project (u:=660) (Blocks.order 8) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((project (u:=587) (Blocks.order 8) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (project (u:=232) (Blocks.order 8) q check43 (by decide +kernel)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater9

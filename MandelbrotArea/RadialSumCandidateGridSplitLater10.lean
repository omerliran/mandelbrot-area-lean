module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater10

/-!
# Individual orders in the later range, group 10
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater10
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979)
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470) 3389275 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 3) (selected q check0)).append
            (project (u:=182) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=1079) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=79) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=31922) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 3) (selected q check5)).append
            ((project (u:=1319) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=2959) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=28612) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=10402) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=3119) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=7307) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=5480) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=38573) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=1620) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=59521) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=22385) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=974) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=11817) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=8308) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=39499) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=7660) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=3230) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=3646) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=2794) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=6947) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=6619) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=8873) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2888459) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=1579) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=3023) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=21198) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=838) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=4938) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=6017) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=3820) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=6474) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=50947) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=2949) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=41300) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=3570) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=31278) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=4030) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=2766) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=1163) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979)
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470) 501106 := by
  have q := later_sound
  exact (((((project (u:=1753) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=11558) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=8334) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=3248) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=26060) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=3065) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=9091) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=336) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1338) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=4489) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=850) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=4873) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=737) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=2548) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=3233) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=3374) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1692) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=3514) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=4004) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=159739) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=2253) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=2272) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=2445) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=477) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=2145) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=3323) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=614) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=587) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=4504) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1589) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=3534) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=193806) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=1635) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1747) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=2342) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=1018) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=632) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=5194) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=1947) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=3788) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=2071) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=842) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=1225) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=6839) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=441) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979)
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470) 106027 := by
  have q := later_sound
  exact (((((project (u:=11195) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=2959) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=444) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1090) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=748) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=2848) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=11966) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=136) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=488) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=198) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=598) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=350) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=499) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=270) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=710) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=699) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=2236) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=8868) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=164) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=537) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=334) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=175) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=301) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=13483) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=13471) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=396) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=174) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=119) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=15371) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=554) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check30)).append
            ((project (u:=403) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=9119) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=371) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=1925) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=142) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=445) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=345) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=448) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=339) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=186) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=151) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=247) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=439) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=86) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979)
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470) 79679 := by
  have q := later_sound
  exact (((((project (u:=2483) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=188) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=60013) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=704) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=882) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=196) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=660) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=29) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=112) (Blocks.order 6) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check12))).append
          ((project (u:=18) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check14)).append
              (skip_packet (Blocks.order 6) (selected q check15))))).append
        (((project (u:=279) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=406) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=616) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check19)).append
            ((project (u:=842) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=556) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=1779) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=907) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=1470) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=883) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=840) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((skip_packet (Blocks.order 6) (selected q check30)).append
            ((project (u:=1447) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=1208) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            ((project (u:=770) (Blocks.order 6) q check34 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check35)))).append
          ((skip_packet (Blocks.order 6) (selected q check36)).append
            ((skip_packet (Blocks.order 6) (selected q check37)).append
              (project (u:=765) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((project (u:=941) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check40)).append
              (skip_packet (Blocks.order 6) (selected q check41)))).append
          ((skip_packet (Blocks.order 6) (selected q check42)).append
            ((project (u:=300) (Blocks.order 6) q check43 (by decide +kernel)).append
              (project (u:=385) (Blocks.order 6) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979)
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470) 13324 := by
  have q := later_sound
  exact (((((project (u:=263) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=62) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=56) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=3105) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((project (u:=3561) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((project (u:=60) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=64) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=58) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((project (u:=123) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=69) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=55) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=57) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=58) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((project (u:=142) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (project (u:=164) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((project (u:=60) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=57) (Blocks.order 7) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((project (u:=58) (Blocks.order 7) q check36 (by decide +kernel)).append
            ((project (u:=66) (Blocks.order 7) q check37 (by decide +kernel)).append
              (project (u:=63) (Blocks.order 7) q check38 (by decide +kernel))))).append
        (((project (u:=88) (Blocks.order 7) q check39 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((project (u:=4978) (Blocks.order 7) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2515937614456430988658331121324133057960723326664712930344311400588880318339831117436433879936979)
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470) 2418 := by
  have q := later_sound
  exact (((((project (u:=305) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((project (u:=454) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((project (u:=155) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=509) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=193) (Blocks.order 8) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((project (u:=305) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((skip_packet (Blocks.order 8) (selected q check36)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((project (u:=497) (Blocks.order 8) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater10

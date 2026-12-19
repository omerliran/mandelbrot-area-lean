module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater43

/-!
# Individual orders in the later range, group 43
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater43
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545)
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198) 4812595 := by
  have q := later_sound
  exact (((((project (u:=7362) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=2853) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=26029) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=2203) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=10006) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=14626) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=13573) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=3504) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=5644) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=7067) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=42728) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=3595) (Blocks.order 3) q check11 (by decide +kernel)).append
            ((project (u:=8921) (Blocks.order 3) q check12 (by decide +kernel)).append
              (project (u:=1799) (Blocks.order 3) q check13 (by decide +kernel)))).append
          ((project (u:=10320) (Blocks.order 3) q check14 (by decide +kernel)).append
            ((project (u:=2454) (Blocks.order 3) q check15 (by decide +kernel)).append
              (project (u:=2903) (Blocks.order 3) q check16 (by decide +kernel))))).append
        (((project (u:=5900) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=108368) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=1801) (Blocks.order 3) q check19 (by decide +kernel)))).append
          ((project (u:=5858) (Blocks.order 3) q check20 (by decide +kernel)).append
            ((project (u:=4189) (Blocks.order 3) q check21 (by decide +kernel)).append
              (project (u:=3996) (Blocks.order 3) q check22 (by decide +kernel))))))).append
    (((((project (u:=36585) (Blocks.order 3) q check23 (by decide +kernel)).append
            (project (u:=2026272) (Blocks.order 3) q check24 (by decide +kernel))).append
          ((project (u:=3540) (Blocks.order 3) q check25 (by decide +kernel)).append
            ((project (u:=5137) (Blocks.order 3) q check26 (by decide +kernel)).append
              (project (u:=1973) (Blocks.order 3) q check27 (by decide +kernel))))).append
        (((project (u:=6103) (Blocks.order 3) q check28 (by decide +kernel)).append
            ((project (u:=30653) (Blocks.order 3) q check29 (by decide +kernel)).append
              (project (u:=2916) (Blocks.order 3) q check30 (by decide +kernel)))).append
          ((project (u:=6538) (Blocks.order 3) q check31 (by decide +kernel)).append
            ((project (u:=33092) (Blocks.order 3) q check32 (by decide +kernel)).append
              (project (u:=2244890) (Blocks.order 3) q check33 (by decide +kernel)))))).append
      ((((project (u:=11277) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=2152) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=31364) (Blocks.order 3) q check36 (by decide +kernel)))).append
          ((project (u:=4930) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=34500) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=3785) (Blocks.order 3) q check39 (by decide +kernel))))).append
        (((project (u:=8402) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=3779) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=2334) (Blocks.order 3) q check42 (by decide +kernel)))).append
          ((project (u:=1234) (Blocks.order 3) q check43 (by decide +kernel)).append
            ((project (u:=15266) (Blocks.order 3) q check44 (by decide +kernel)).append
              (project (u:=174) (Blocks.order 3) q check45 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545)
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198) 380981 := by
  have q := later_sound
  exact (((((project (u:=257) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1714) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1577) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2157) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1691) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1370) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=2063) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=2240) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=2180) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=2632) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1838) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=3239) (Blocks.order 4) q check11 (by decide +kernel)).append
            ((project (u:=1356) (Blocks.order 4) q check12 (by decide +kernel)).append
              (project (u:=2288) (Blocks.order 4) q check13 (by decide +kernel)))).append
          ((project (u:=1409) (Blocks.order 4) q check14 (by decide +kernel)).append
            ((project (u:=1155) (Blocks.order 4) q check15 (by decide +kernel)).append
              (project (u:=5954) (Blocks.order 4) q check16 (by decide +kernel))))).append
        (((project (u:=6800) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=558) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=6801) (Blocks.order 4) q check19 (by decide +kernel)))).append
          ((project (u:=2387) (Blocks.order 4) q check20 (by decide +kernel)).append
            ((project (u:=747) (Blocks.order 4) q check21 (by decide +kernel)).append
              (project (u:=5238) (Blocks.order 4) q check22 (by decide +kernel))))))).append
    (((((project (u:=828) (Blocks.order 4) q check23 (by decide +kernel)).append
            (project (u:=1401) (Blocks.order 4) q check24 (by decide +kernel))).append
          ((project (u:=2135) (Blocks.order 4) q check25 (by decide +kernel)).append
            ((project (u:=117680) (Blocks.order 4) q check26 (by decide +kernel)).append
              (project (u:=481) (Blocks.order 4) q check27 (by decide +kernel))))).append
        (((project (u:=2095) (Blocks.order 4) q check28 (by decide +kernel)).append
            ((project (u:=2276) (Blocks.order 4) q check29 (by decide +kernel)).append
              (project (u:=1822) (Blocks.order 4) q check30 (by decide +kernel)))).append
          ((project (u:=304) (Blocks.order 4) q check31 (by decide +kernel)).append
            ((project (u:=2896) (Blocks.order 4) q check32 (by decide +kernel)).append
              (project (u:=1595) (Blocks.order 4) q check33 (by decide +kernel)))))).append
      ((((project (u:=688) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=812) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=172028) (Blocks.order 4) q check36 (by decide +kernel)))).append
          ((project (u:=2665) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=7639) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=750) (Blocks.order 4) q check39 (by decide +kernel))))).append
        (((project (u:=711) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=817) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=191) (Blocks.order 4) q check42 (by decide +kernel)))).append
          ((project (u:=2408) (Blocks.order 4) q check43 (by decide +kernel)).append
            ((project (u:=1108) (Blocks.order 4) q check44 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check45)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545)
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198) 114403 := by
  have q := later_sound
  exact (((((project (u:=1499) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=146) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=458) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=352) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=2236) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=2117) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=150) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=4015) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=529) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=10529) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=487) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=11517) (Blocks.order 5) q check11 (by decide +kernel)).append
            ((project (u:=174) (Blocks.order 5) q check12 (by decide +kernel)).append
              (project (u:=9935) (Blocks.order 5) q check13 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check14)).append
            ((project (u:=306) (Blocks.order 5) q check15 (by decide +kernel)).append
              (project (u:=938) (Blocks.order 5) q check16 (by decide +kernel))))).append
        (((project (u:=629) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=420) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=789) (Blocks.order 5) q check19 (by decide +kernel)))).append
          ((project (u:=459) (Blocks.order 5) q check20 (by decide +kernel)).append
            ((project (u:=6114) (Blocks.order 5) q check21 (by decide +kernel)).append
              (project (u:=278) (Blocks.order 5) q check22 (by decide +kernel))))))).append
    (((((project (u:=499) (Blocks.order 5) q check23 (by decide +kernel)).append
            (project (u:=99) (Blocks.order 5) q check24 (by decide +kernel))).append
          ((project (u:=183) (Blocks.order 5) q check25 (by decide +kernel)).append
            ((project (u:=62) (Blocks.order 5) q check26 (by decide +kernel)).append
              (project (u:=16274) (Blocks.order 5) q check27 (by decide +kernel))))).append
        (((project (u:=443) (Blocks.order 5) q check28 (by decide +kernel)).append
            ((project (u:=341) (Blocks.order 5) q check29 (by decide +kernel)).append
              (project (u:=311) (Blocks.order 5) q check30 (by decide +kernel)))).append
          ((project (u:=8990) (Blocks.order 5) q check31 (by decide +kernel)).append
            ((project (u:=500) (Blocks.order 5) q check32 (by decide +kernel)).append
              (project (u:=491) (Blocks.order 5) q check33 (by decide +kernel)))))).append
      ((((project (u:=149) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=7934) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=324) (Blocks.order 5) q check36 (by decide +kernel)))).append
          ((project (u:=417) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=10814) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=152) (Blocks.order 5) q check39 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check40)).append
            ((skip_packet (Blocks.order 5) (selected q check41)).append
              (project (u:=1411) (Blocks.order 5) q check42 (by decide +kernel)))).append
          ((project (u:=10745) (Blocks.order 5) q check43 (by decide +kernel)).append
            ((project (u:=187) (Blocks.order 5) q check44 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check45)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545)
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198) 18051 := by
  have q := later_sound
  exact (((((project (u:=285) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=82) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=167) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=154) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=259) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=1356) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=177) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=907) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=1060) (Blocks.order 6) q check11 (by decide +kernel)).append
            ((project (u:=17) (Blocks.order 6) q check12 (by decide +kernel)).append
              (project (u:=778) (Blocks.order 6) q check13 (by decide +kernel)))).append
          ((project (u:=609) (Blocks.order 6) q check14 (by decide +kernel)).append
            ((project (u:=118) (Blocks.order 6) q check15 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check16))))).append
        (((skip_packet (Blocks.order 6) (selected q check17)).append
            ((skip_packet (Blocks.order 6) (selected q check18)).append
              (project (u:=629) (Blocks.order 6) q check19 (by decide +kernel)))).append
          ((project (u:=415) (Blocks.order 6) q check20 (by decide +kernel)).append
            ((project (u:=305) (Blocks.order 6) q check21 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check22))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check23)).append
            (project (u:=1029) (Blocks.order 6) q check24 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check25)).append
            ((project (u:=393) (Blocks.order 6) q check26 (by decide +kernel)).append
              (project (u:=285) (Blocks.order 6) q check27 (by decide +kernel))))).append
        (((project (u:=1666) (Blocks.order 6) q check28 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check29)).append
              (project (u:=490) (Blocks.order 6) q check30 (by decide +kernel)))).append
          ((project (u:=471) (Blocks.order 6) q check31 (by decide +kernel)).append
            ((project (u:=41) (Blocks.order 6) q check32 (by decide +kernel)).append
              (project (u:=1187) (Blocks.order 6) q check33 (by decide +kernel)))))).append
      ((((project (u:=585) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=1054) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=645) (Blocks.order 6) q check36 (by decide +kernel)))).append
          ((project (u:=615) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=497) (Blocks.order 6) q check38 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check39))))).append
        (((skip_packet (Blocks.order 6) (selected q check40)).append
            ((project (u:=629) (Blocks.order 6) q check41 (by decide +kernel)).append
              (project (u:=145) (Blocks.order 6) q check42 (by decide +kernel)))).append
          ((project (u:=1001) (Blocks.order 6) q check43 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check44)).append
              (skip_packet (Blocks.order 6) (selected q check45)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545)
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198) 3730 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (project (u:=62) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((project (u:=57) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=70) (Blocks.order 7) q check11 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check12)).append
              (skip_packet (Blocks.order 7) (selected q check13)))).append
          ((skip_packet (Blocks.order 7) (selected q check14)).append
            ((skip_packet (Blocks.order 7) (selected q check15)).append
              (skip_packet (Blocks.order 7) (selected q check16))))).append
        (((skip_packet (Blocks.order 7) (selected q check17)).append
            ((skip_packet (Blocks.order 7) (selected q check18)).append
              (skip_packet (Blocks.order 7) (selected q check19)))).append
          ((project (u:=63) (Blocks.order 7) q check20 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check21)).append
              (skip_packet (Blocks.order 7) (selected q check22))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check23)).append
            (skip_packet (Blocks.order 7) (selected q check24))).append
          ((skip_packet (Blocks.order 7) (selected q check25)).append
            ((skip_packet (Blocks.order 7) (selected q check26)).append
              (skip_packet (Blocks.order 7) (selected q check27))))).append
        (((skip_packet (Blocks.order 7) (selected q check28)).append
            ((project (u:=3296) (Blocks.order 7) q check29 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check30)))).append
          ((skip_packet (Blocks.order 7) (selected q check31)).append
            ((skip_packet (Blocks.order 7) (selected q check32)).append
              (project (u:=55) (Blocks.order 7) q check33 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check34)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (skip_packet (Blocks.order 7) (selected q check36)))).append
          ((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (skip_packet (Blocks.order 7) (selected q check39))))).append
        (((skip_packet (Blocks.order 7) (selected q check40)).append
            ((project (u:=64) (Blocks.order 7) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check42)))).append
          ((project (u:=63) (Blocks.order 7) q check43 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check44)).append
              (skip_packet (Blocks.order 7) (selected q check45)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545)
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198) 503 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((project (u:=203) (Blocks.order 8) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            ((skip_packet (Blocks.order 8) (selected q check12)).append
              (skip_packet (Blocks.order 8) (selected q check13)))).append
          ((skip_packet (Blocks.order 8) (selected q check14)).append
            ((skip_packet (Blocks.order 8) (selected q check15)).append
              (skip_packet (Blocks.order 8) (selected q check16))))).append
        (((skip_packet (Blocks.order 8) (selected q check17)).append
            ((skip_packet (Blocks.order 8) (selected q check18)).append
              (skip_packet (Blocks.order 8) (selected q check19)))).append
          ((skip_packet (Blocks.order 8) (selected q check20)).append
            ((skip_packet (Blocks.order 8) (selected q check21)).append
              (skip_packet (Blocks.order 8) (selected q check22))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check23)).append
            (skip_packet (Blocks.order 8) (selected q check24))).append
          ((skip_packet (Blocks.order 8) (selected q check25)).append
            ((skip_packet (Blocks.order 8) (selected q check26)).append
              (skip_packet (Blocks.order 8) (selected q check27))))).append
        (((skip_packet (Blocks.order 8) (selected q check28)).append
            ((project (u:=300) (Blocks.order 8) q check29 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check30)))).append
          ((skip_packet (Blocks.order 8) (selected q check31)).append
            ((skip_packet (Blocks.order 8) (selected q check32)).append
              (skip_packet (Blocks.order 8) (selected q check33)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check34)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (skip_packet (Blocks.order 8) (selected q check36)))).append
          ((skip_packet (Blocks.order 8) (selected q check37)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (skip_packet (Blocks.order 8) (selected q check39))))).append
        (((skip_packet (Blocks.order 8) (selected q check40)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))).append
          ((skip_packet (Blocks.order 8) (selected q check43)).append
            ((skip_packet (Blocks.order 8) (selected q check44)).append
              (skip_packet (Blocks.order 8) (selected q check45)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater43

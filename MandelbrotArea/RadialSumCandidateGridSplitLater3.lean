module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater3

/-!
# Individual orders in the later range, group 3
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater3
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526)
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158) 2384004 := by
  have q := later_sound
  exact (((((project (u:=2204) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=2209) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=39233) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=13582) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=5090) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=237) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=1627) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=1151) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=846) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=25640) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=4752) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=6778) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=25461) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=6023) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=1034) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=1982) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=23889) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=3820) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=9774) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=4632) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=3035) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=99808) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=1890013) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=35068) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=25063) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=1909) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=5076) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=2561) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=13722) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=4067) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=5270) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=2227) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=21180) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=5788) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=2386) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=1480) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=5385) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=1202) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=34540) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=20294) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=964) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=13769) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=7372) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=1861) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526)
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158) 493957 := by
  have q := later_sound
  exact (((((project (u:=6863) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=11429) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1595) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2569) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=428) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=270) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=123) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1771) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1187) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=387) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=3905) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=4317) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=1612) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=864) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=149159) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=4530) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=405) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=291) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=4688) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=94242) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=1523) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=8416) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=513) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=2272) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=2112) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=548) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=2010) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=24390) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1205) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=4250) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=1678) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=552) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=3868) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1979) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=1203) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=128388) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=1785) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=755) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=8201) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1948) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=186) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=2025) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=3030) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=485) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526)
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158) 1025391 := by
  have q := later_sound
  exact (((((project (u:=22187) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=681) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=434) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=885) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=13776) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1307) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=2227) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=892840) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=2381) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=387) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=404) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=8510) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=141) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=10263) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=330) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=1449) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=241) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=7560) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=43) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=4602) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=1076) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=74) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=688) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=310) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=196) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=7161) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=2104) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=10153) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=154) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=277) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=9618) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=228) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=627) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=598) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=477) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=277) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=8466) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=8995) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=811) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=357) (Blocks.order 5) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check40)))).append
          ((skip_packet (Blocks.order 5) (selected q check41)).append
            ((project (u:=755) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=1341) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526)
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158) 152829 := by
  have q := later_sound
  exact (((((project (u:=1838) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=65) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=1555) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=275) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=1772) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=67048) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=896) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=738) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=709) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=410) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=731) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=1403) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=454) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=252) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=485) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=489) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=972) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=195) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=337) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=1245) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=480) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=783) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=478) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=595) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=643) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=606) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((project (u:=1309) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=86) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=593) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            (project (u:=1249) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=383) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=442) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=1178) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((project (u:=15) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=61292) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=448) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check42)).append
              (project (u:=380) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526)
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158) 19928 := by
  have q := later_sound
  exact (((((project (u:=261) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=169) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=90) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=3877) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((project (u:=3468) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=54) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=3032) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=54) (Blocks.order 7) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((project (u:=57) (Blocks.order 7) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=64) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((project (u:=77) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((project (u:=54) (Blocks.order 7) q check28 (by decide +kernel)).append
              (project (u:=3598) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (project (u:=55) (Blocks.order 7) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (project (u:=4914) (Blocks.order 7) q check40 (by decide +kernel)))).append
          ((project (u:=104) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526)
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158) 3623 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=245) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=709) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((project (u:=422) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (project (u:=446) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=339) (Blocks.order 8) q check8 (by decide +kernel)).append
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
            ((project (u:=251) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (project (u:=266) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            (project (u:=214) (Blocks.order 8) q check34 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (project (u:=480) (Blocks.order 8) q check40 (by decide +kernel)))).append
          ((project (u:=251) (Blocks.order 8) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater3

module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater57

/-!
# Individual orders in the later range, group 57
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater57
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723 1896478 := by
  have q := later_sound
  exact (((((project (u:=2859) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=2025) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4422) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=3508) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=8168) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=12860) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=1633) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=27939) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=3493) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=2971) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=6351) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=50615) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=1213333) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=3322) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=176102) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=6051) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=23927) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=560) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=17465) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=2022) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=874) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=21722) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=1524) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=23373) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=1133) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=49533) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=168) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=1845) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=6476) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=2200) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=21549) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=3623) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=44329) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=11304) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=1671) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=9142) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=23698) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=8267) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=4588) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=8994) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=3811) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=3445) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=67608) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=5975) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723 359021 := by
  have q := later_sound
  exact (((((project (u:=989) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=276) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=638) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=3757) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3597) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1536) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=5108) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=676) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1011) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=2774) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=2014) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=3230) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=64572) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=4767) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=557) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1746) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=365) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=33502) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1582) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=67921) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=2210) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=1237) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=5497) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=4441) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=935) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=64046) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=11502) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=2456) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=679) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=9076) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=14852) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=479) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=5099) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=3986) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=6740) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=1758) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=1553) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=4714) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=986) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=4806) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=4850) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=1464) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=3952) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=1085) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723 362228 := by
  have q := later_sound
  exact (((((project (u:=297) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=354) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=525) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=451) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=906) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=982) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=5746) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=888) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=76) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=86) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=286) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=6784) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=3507) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=118) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=6774) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=8146) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=441) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=1576) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=1089) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=290) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=3581) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=615) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1302) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=975) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=461) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=273872) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=1884) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=10020) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=375) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=1056) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=18931) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=582) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=399) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=994) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=661) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=442) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=459) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=1067) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=2690) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=644) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=551) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=411) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=557) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=377) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723 107284 := by
  have q := later_sound
  exact (((((project (u:=258) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=21836) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=338) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=321) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=403) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=279) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=262) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=325) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=206) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=50) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=29786) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=1230) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=242) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=1484) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=362) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=26) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check17)).append
              (project (u:=545) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=594) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=21723) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=305) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=219) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=50) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=8587) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=730) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=458) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=13014) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=848) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=1289) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=84) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=947) (Blocks.order 6) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            (skip_packet (Blocks.order 6) (selected q check34))).append
          ((skip_packet (Blocks.order 6) (selected q check35)).append
            ((skip_packet (Blocks.order 6) (selected q check36)).append
              (project (u:=231) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((project (u:=193) (Blocks.order 6) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check40)))).append
          ((skip_packet (Blocks.order 6) (selected q check41)).append
            ((project (u:=39) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=20) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723 16548 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (project (u:=1181) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (project (u:=2000) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((project (u:=1560) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=34) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=2200) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((project (u:=50) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=1474) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=33) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=1165) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=992) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((project (u:=2104) (Blocks.order 7) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((project (u:=1591) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=116) (Blocks.order 7) q check28 (by decide +kernel)).append
              (project (u:=170) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((project (u:=64) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=108) (Blocks.order 7) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((project (u:=1706) (Blocks.order 7) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723 3005 := by
  have q := later_sound
  exact (((((project (u:=127) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=103) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=93) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((project (u:=128) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=116) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (project (u:=92) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=277) (Blocks.order 8) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (project (u:=222) (Blocks.order 8) q check10 (by decide +kernel)))))).append
      ((((project (u:=113) (Blocks.order 8) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((project (u:=242) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (project (u:=108) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((project (u:=111) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=162) (Blocks.order 8) q check20 (by decide +kernel)).append
              (project (u:=150) (Blocks.order 8) q check21 (by decide +kernel))))))).append
    (((((project (u:=73) (Blocks.order 8) q check22 (by decide +kernel)).append
            (project (u:=151) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=167) (Blocks.order 8) q check25 (by decide +kernel)).append
              (project (u:=214) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((project (u:=210) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((project (u:=146) (Blocks.order 8) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater57

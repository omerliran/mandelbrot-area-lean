module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater4

/-!
# Individual orders in the later range, group 4
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater4
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158)
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491) 873464 := by
  have q := later_sound
  exact (((((project (u:=392005) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=6303) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=2500) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=5577) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=111797) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=3233) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=2511) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=42554) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=2034) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=23944) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=17344) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=9017) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=1215) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 3) (selected q check13)).append
            ((project (u:=728) (Blocks.order 3) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check15))))).append
        (((project (u:=1126) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=11556) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=636) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=250) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=60) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=571) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 3) (selected q check22)).append
            (project (u:=35) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=311) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check25)).append
              (project (u:=2659) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=276) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=390) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=1236) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=464) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check31)).append
              (project (u:=521) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=1858) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=14023) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=13463) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=20199) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=3923) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=48264) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=2634) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=112606) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=5323) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=4753) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=5565) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158)
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491) 573563 := by
  have q := later_sound
  exact (((((project (u:=31274) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=2226) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=370) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=6362) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=7167) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=643) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=6105) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=4074) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1257) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=2363) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1919) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1507) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=460) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=28829) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=8976) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=167742) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1972) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=6729) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=5369) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=23074) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=7193) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=3756) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=604) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=2574) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1185) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=951) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=8822) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=20041) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=4040) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=5861) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=127264) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=28220) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=1811) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=557) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=1568) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=1833) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=1916) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=2933) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=2885) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=2710) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=9721) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=1179) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=324) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=27197) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158)
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491) 825430 := by
  have q := later_sound
  exact (((((project (u:=1804) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1581) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=15055) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=881) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=650) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1229) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=286) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=518) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=2101) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=220) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=501) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=246) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=10422) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=934) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=634) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=2118) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=11780) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=632) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=237) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=3046) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=980) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=1650) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=8997) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=702237) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=1978) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=9208) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=1031) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=2596) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=103) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=845) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=10243) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=626) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=1565) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=6762) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=164) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=447) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=1956) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=631) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=589) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=108) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=1092) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=421) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=14722) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=1604) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158)
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491) 153554 := by
  have q := later_sound
  exact (((((project (u:=397) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=78) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=1546) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=116) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((project (u:=160) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=805) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=926) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=57254) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=110) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=734) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=618) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=683) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=211) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((project (u:=315) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=1411) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=657) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=723) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=36564) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=704) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=685) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=647) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=730) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=132) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=169) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=1011) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=152) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=41297) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=1865) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=108) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=839) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=155) (Blocks.order 6) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check37))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((skip_packet (Blocks.order 6) (selected q check39)).append
              (skip_packet (Blocks.order 6) (selected q check40)))).append
          ((project (u:=113) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=1240) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=399) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158)
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491) 34346 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=74) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((project (u:=4049) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((project (u:=75) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=3218) (Blocks.order 7) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=54) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=107) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=7142) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=63) (Blocks.order 7) q check20 (by decide +kernel)).append
              (project (u:=2716) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=1643) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((project (u:=2483) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=55) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((project (u:=5894) (Blocks.order 7) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((project (u:=2264) (Blocks.order 7) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((project (u:=80) (Blocks.order 7) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((project (u:=4304) (Blocks.order 7) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((project (u:=125) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2842681050232510172516198714566097517690821566449142355245162570447541595610196289455416771946158)
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491) 6527 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=260) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=358) (Blocks.order 8) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((project (u:=412) (Blocks.order 8) q check11 (by decide +kernel)).append
            (project (u:=420) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (project (u:=274) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((project (u:=253) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((project (u:=197) (Blocks.order 8) q check17 (by decide +kernel)).append
              (project (u:=280) (Blocks.order 8) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=214) (Blocks.order 8) q check20 (by decide +kernel)).append
              (project (u:=382) (Blocks.order 8) q check21 (by decide +kernel))))))).append
    (((((project (u:=182) (Blocks.order 8) q check22 (by decide +kernel)).append
            (project (u:=523) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((project (u:=349) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((project (u:=136) (Blocks.order 8) q check25 (by decide +kernel)).append
              (project (u:=404) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((project (u:=392) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((project (u:=409) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (project (u:=123) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((project (u:=294) (Blocks.order 8) q check33 (by decide +kernel)).append
            (project (u:=265) (Blocks.order 8) q check34 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((project (u:=400) (Blocks.order 8) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater4

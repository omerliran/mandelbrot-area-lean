module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater50

/-!
# Individual orders in the later range, group 50
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater50
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471 430401 := by
  have q := later_sound
  exact (((((project (u:=24810) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=4891) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=7402) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=1750) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=10284) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=9143) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=7440) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=6925) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=72185) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=3539) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=42716) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=1925) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=943) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=371) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=273) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=12265) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=8371) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=61) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=217) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=3673) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=2811) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=2541) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=1203) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=1038) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=443) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=75) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=414) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=557) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=134) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=208) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=774) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=6360) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=11808) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=9758) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=15986) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=6331) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=27770) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=10918) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=75694) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=3336) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=2643) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=21152) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=3686) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=4149) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=1428) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471 407014 := by
  have q := later_sound
  exact (((((project (u:=1882) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=404) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=13816) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=18894) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=498) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1110) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=4364) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=404) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=8327) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=2318) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=3128) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=3729) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=365) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=1112) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=81723) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=13276) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=5322) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=1946) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=4370) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=3271) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=16800) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=1370) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=19002) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=2514) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=116423) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=2394) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=6114) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=2554) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=17553) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=2553) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=6127) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1582) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=2273) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1101) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=4862) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=1154) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=2520) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=4323) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=4443) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=12108) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=575) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=5630) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=967) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=847) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=966) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471 573099 := by
  have q := later_sound
  exact (((((project (u:=213) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=256) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=769) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1766) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=350) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=7189) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=274) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=8778) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=379) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=1327) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=402) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=763) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=5844) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=5883) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=1207) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=2050) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=470371) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=1158) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=1162) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=660) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=1187) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=5605) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1243) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=1263) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=6659) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=1370) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=522) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=588) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=378) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=9597) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=746) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=817) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=178) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=307) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=414) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=6866) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=10518) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=1997) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=582) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=1298) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=551) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=553) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=8640) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=419) (Blocks.order 5) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471 175669 := by
  have q := later_sound
  exact (((((project (u:=702) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=41689) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=61) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=123) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=552) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=113) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=754) (Blocks.order 6) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((project (u:=71) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=49) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=31) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=381) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=812) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=24187) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=393) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=1058) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=108) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=978) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=26034) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=430) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=114) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=914) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=162) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=542) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=1187) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=519) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=39693) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=541) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=135) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=682) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=430) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=417) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=69) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            ((project (u:=585) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=458) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=717) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=327) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=27) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check39)).append
            ((project (u:=117) (Blocks.order 6) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check41)))).append
          ((project (u:=769) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=28274) (Blocks.order 6) q check43 (by decide +kernel)).append
              (project (u:=464) (Blocks.order 6) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471 31378 := by
  have q := later_sound
  exact (((((project (u:=3512) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (project (u:=1933) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=2702) (Blocks.order 7) q check11 (by decide +kernel)).append
            (project (u:=1161) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=1628) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=1960) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=3162) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((project (u:=4307) (Blocks.order 7) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((project (u:=110) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((project (u:=2169) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((project (u:=2376) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=25) (Blocks.order 7) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((project (u:=1838) (Blocks.order 7) q check33 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((project (u:=113) (Blocks.order 7) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (project (u:=2627) (Blocks.order 7) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((project (u:=1683) (Blocks.order 7) q check43 (by decide +kernel)).append
              (project (u:=72) (Blocks.order 7) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471 5970 := by
  have q := later_sound
  exact (((((project (u:=147) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=147) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((project (u:=149) (Blocks.order 8) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=152) (Blocks.order 8) q check6 (by decide +kernel)).append
              (project (u:=120) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((project (u:=255) (Blocks.order 8) q check11 (by decide +kernel)).append
            (project (u:=255) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((project (u:=204) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((project (u:=89) (Blocks.order 8) q check14 (by decide +kernel)).append
              (project (u:=274) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((project (u:=249) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((project (u:=125) (Blocks.order 8) q check17 (by decide +kernel)).append
              (project (u:=283) (Blocks.order 8) q check18 (by decide +kernel)))).append
          ((project (u:=199) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((project (u:=459) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((project (u:=293) (Blocks.order 8) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=299) (Blocks.order 8) q check25 (by decide +kernel)).append
              (project (u:=178) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((project (u:=228) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((project (u:=450) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((project (u:=135) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=283) (Blocks.order 8) q check33 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((skip_packet (Blocks.order 8) (selected q check36)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (project (u:=375) (Blocks.order 8) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (project (u:=143) (Blocks.order 8) q check41 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((project (u:=174) (Blocks.order 8) q check43 (by decide +kernel)).append
              (project (u:=305) (Blocks.order 8) q check44 (by decide +kernel)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater50

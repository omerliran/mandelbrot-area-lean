module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater51

/-!
# Individual orders in the later range, group 51
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater51
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154 2254703 := by
  have q := later_sound
  exact (((((project (u:=5579) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=260007) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=5013) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=106063) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=9455) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=7072) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=17246) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=1560) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=1320) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=3480) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=3986) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=1680) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=6268) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=30257) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=3549) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=8507) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=16308) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=6030) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=4989) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=4599) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=2226) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=1409446) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=2416) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=16634) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=12851) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=177912) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=3311) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=4765) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=4010) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=4585) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=20177) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=4466) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=2741) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=9029) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=2194) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=16407) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=21467) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=23934) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=3702) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=4193) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=164) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=1692) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=3413) (Blocks.order 3) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154 485154 := by
  have q := later_sound
  exact (((((project (u:=802) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=21872) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=454) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=6765) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3316) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2372) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=1006) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=2355) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=86168) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=1023) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=86277) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1877) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=1447) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=1355) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=3081) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1493) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=4807) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=559) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=2687) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=70075) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=2276) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=1418) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=4588) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=648) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=12226) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=1459) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=7103) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=799) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=5497) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1239) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=5246) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=932) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=3571) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=2005) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=601) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=2322) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=1504) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=469) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=3087) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=127208) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=588) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=296) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=281) (Blocks.order 4) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154 538050 := by
  have q := later_sound
  exact (((((project (u:=2209) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=54) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1399) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1051) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1392) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=209) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=244) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=4705) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=1063) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=302) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=5175) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=334) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=7437) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=142) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=351) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=6079) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=5704) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=151) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=74) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=3259) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=1149) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=351) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=787) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=844) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=162) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=32026) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=760) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=934) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=828) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=142) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=769) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=7691) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=200) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=158) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=7139) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=328) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=241) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=636) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=496) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=1368) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=10843) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=414242) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=14385) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=237) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154 85907 := by
  have q := later_sound
  exact (((((project (u:=267) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=205) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=619) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=314) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((project (u:=226) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=1124) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=40343) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=932) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=1103) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=427) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check13)).append
            ((project (u:=1671) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=1044) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((project (u:=358) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((project (u:=752) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=323) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=1517) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (skip_packet (Blocks.order 6) (selected q check23))).append
          ((project (u:=1523) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=1708) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=101) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=949) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=34) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check30)).append
            ((project (u:=1036) (Blocks.order 6) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check32)))))).append
      ((((project (u:=58) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=501) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=398) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check36)).append
              (project (u:=610) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=488) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=455) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=824) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=23889) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=1278) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=773) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154 13282 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=69) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=3215) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=154) (Blocks.order 7) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=2105) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=44) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((project (u:=90) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=2244) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=94) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=67) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=283) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (project (u:=141) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((project (u:=2331) (Blocks.order 7) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (project (u:=1209) (Blocks.order 7) q check40 (by decide +kernel)))).append
          ((project (u:=1236) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      565098734690813868884846272423781384661469777595451699595223477223997352903682850495117546148471
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154 2176 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=133) (Blocks.order 8) q check6 (by decide +kernel)).append
              (project (u:=165) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=196) (Blocks.order 8) q check8 (by decide +kernel)).append
            ((project (u:=125) (Blocks.order 8) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((project (u:=187) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((project (u:=141) (Blocks.order 8) q check22 (by decide +kernel)).append
            (project (u:=214) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((project (u:=126) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=175) (Blocks.order 8) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (project (u:=155) (Blocks.order 8) q check40 (by decide +kernel)))).append
          ((project (u:=316) (Blocks.order 8) q check41 (by decide +kernel)).append
            ((project (u:=243) (Blocks.order 8) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater51

module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater52

/-!
# Individual orders in the later range, group 52
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater52
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531 1930909 := by
  have q := later_sound
  exact (((((project (u:=3554) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=69670) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=7147) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=10924) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=23684) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=6383) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=2505) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=40600) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=2086) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=1568) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=1939) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=376) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=1572) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=492) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=1703) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=2880) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=7374) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=4714) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=4224) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=31024) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=3151) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=38015) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=5018) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=1260650) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=5465) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=4262) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=23618) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=4525) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2443) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=7436) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=4496) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=3537) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=239917) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=2930) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=9289) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=7375) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=11354) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=12336) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=14114) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=8433) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=3136) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=2789) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=31693) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=508) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531 359118 := by
  have q := later_sound
  exact (((((project (u:=201) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=5446) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=696) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=3540) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3616) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2852) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=3788) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=7235) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=699) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=5111) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=16557) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=11651) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=13356) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=387) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=198) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=435) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=881) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=898) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1630) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=3636) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=1499) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=2384) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=1476) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=70555) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=4555) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=14961) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=958) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=1353) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1019) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1247) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=3695) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1281) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=13340) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=2070) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=1243) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=640) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=14893) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=1588) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=2139) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=932) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=2903) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=118675) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=8759) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=4140) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531 700478 := by
  have q := later_sound
  exact (((((project (u:=1166) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=598) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=47) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=209) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=329) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=405) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=1006) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=216) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=3887) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=42524) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=8516) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=2598) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=583127) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=559) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=2482) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=8453) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=73) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=278) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=58) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=379) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=4040) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=200) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=275) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=4007) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=487) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=773) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=2094) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=7057) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=889) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=1200) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=337) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=1113) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=1349) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=847) (Blocks.order 5) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check34))).append
          ((project (u:=1020) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=1531) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=336) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=189) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=3622) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=334) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=691) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=11081) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=96) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531 132278 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=111) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=55) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((project (u:=1722) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=62) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=392) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=3316) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=536) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=3593) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=45399) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=786) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=533) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=512) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=18) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check17)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((skip_packet (Blocks.order 6) (selected q check19)).append
            ((project (u:=358) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=590) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=237) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=206) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=640) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=542) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=97) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=894) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=197) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=198) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=35311) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=196) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=54) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=129) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=108) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=159) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=436) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=31797) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=466) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=860) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=415) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=100) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=1253) (Blocks.order 6) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531 21073 := by
  have q := later_sound
  exact (((((project (u:=1996) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((project (u:=202) (Blocks.order 7) q check6 (by decide +kernel)).append
              (project (u:=145) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((project (u:=331) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=2297) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=403) (Blocks.order 7) q check11 (by decide +kernel)).append
            (project (u:=2590) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (project (u:=2271) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((project (u:=2094) (Blocks.order 7) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (project (u:=231) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((project (u:=3284) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((project (u:=2315) (Blocks.order 7) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((project (u:=92) (Blocks.order 7) q check36 (by decide +kernel)).append
              (project (u:=2664) (Blocks.order 7) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((project (u:=78) (Blocks.order 7) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((project (u:=24) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((project (u:=56) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      600170384542386935765624480492205128775447275695671016607704651157166076711290608466026036394154
      638232403390964706660079246063932144624384461972405080235223592318640631714966065853246182050531 3326 := by
  have q := later_sound
  exact (((((project (u:=111) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((project (u:=164) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=243) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((project (u:=104) (Blocks.order 8) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((project (u:=285) (Blocks.order 8) q check11 (by decide +kernel)).append
            (project (u:=282) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((project (u:=170) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((project (u:=313) (Blocks.order 8) q check14 (by decide +kernel)).append
              (project (u:=121) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((project (u:=200) (Blocks.order 8) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((project (u:=158) (Blocks.order 8) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (project (u:=132) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((project (u:=245) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((project (u:=216) (Blocks.order 8) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=193) (Blocks.order 8) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((project (u:=113) (Blocks.order 8) q check36 (by decide +kernel)).append
              (project (u:=164) (Blocks.order 8) q check37 (by decide +kernel))))).append
        (((project (u:=112) (Blocks.order 8) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater52

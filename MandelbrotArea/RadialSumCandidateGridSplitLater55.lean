module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater55

/-!
# Individual orders in the later range, group 55
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater55
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670 1913856 := by
  have q := later_sound
  exact (((((project (u:=82959) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=11125) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4693) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=4414) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1207) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=8613) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=2935) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=24196) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=1409) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=18955) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=13460) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=15430) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=5356) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=3480) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=1157) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=7538) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=2196) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=17962) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=1303116) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=5243) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=33262) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=1793) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=102527) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=6576) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=3777) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=2114) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=5813) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=16807) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=3065) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=11002) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=3399) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=3265) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=1557) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=29334) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=13987) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=3624) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=1918) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=8922) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=3482) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=23433) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=79289) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=1799) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=17296) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=371) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670 456509 := by
  have q := later_sound
  exact (((((project (u:=590) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1542) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=7546) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=12119) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=14418) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=566) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=2833) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1525) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=15729) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=735) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1115) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=2707) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=902) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=1560) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=367) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1329) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=69764) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=15867) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1824) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=1253) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=131) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=654) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=5324) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1088) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=5127) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=1100) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=65666) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=1894) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=448) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=104205) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=585) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=2272) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=7613) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=2045) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=2165) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=3396) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=3577) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=493) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=1628) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1676) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=84520) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=329) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=5680) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=602) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670 565930 := by
  have q := later_sound
  exact (((((project (u:=76) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=284) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=651) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1504) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=8065) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=97) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=586) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=4771) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=4578) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=1421) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=463) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=126) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=278) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=275) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=64) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=185) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=3430) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=303) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=1106) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=181) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=4140) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=473) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1542) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=1793) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=3341) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=475) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=401) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=5867) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=1026) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=105) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=386) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=6167) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=576) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=1164) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=74) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=9792) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=478453) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=52) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=6464) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=12652) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=642) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=1679) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=222) (Blocks.order 5) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670 112446 := by
  have q := later_sound
  exact (((((project (u:=211) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=493) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=269) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=640) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=299) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=309) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=285) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=52) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=82) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=319) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=562) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=27181) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=1084) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=318) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=33600) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=559) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=994) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=254) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (project (u:=741) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=577) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=297) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=513) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (skip_packet (Blocks.order 6) (selected q check26))))).append
        (((project (u:=718) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=446) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=636) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check30)).append
            ((project (u:=425) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=379) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=624) (Blocks.order 6) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check34))).append
          ((skip_packet (Blocks.order 6) (selected q check35)).append
            ((project (u:=538) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=302) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=376) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=254) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=609) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=116) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=37323) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=61) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670 14212 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=2084) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=1603) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=1852) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=3031) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=32) (Blocks.order 7) q check20 (by decide +kernel)).append
              (project (u:=40) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((project (u:=25) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=31) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (project (u:=1992) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((project (u:=1612) (Blocks.order 7) q check35 (by decide +kernel)).append
            ((project (u:=1878) (Blocks.order 7) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((project (u:=32) (Blocks.order 7) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670 3275 := by
  have q := later_sound
  exact (((((project (u:=104) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((project (u:=132) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=110) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (project (u:=131) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=168) (Blocks.order 8) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (project (u:=164) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((project (u:=270) (Blocks.order 8) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((project (u:=117) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((project (u:=122) (Blocks.order 8) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((project (u:=191) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (project (u:=133) (Blocks.order 8) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (project (u:=135) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=124) (Blocks.order 8) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (project (u:=96) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((project (u:=270) (Blocks.order 8) q check31 (by decide +kernel)).append
              (project (u:=133) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((project (u:=217) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((project (u:=100) (Blocks.order 8) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((project (u:=136) (Blocks.order 8) q check39 (by decide +kernel)).append
              (project (u:=153) (Blocks.order 8) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((project (u:=269) (Blocks.order 8) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater55

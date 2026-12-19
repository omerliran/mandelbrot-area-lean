module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater2

/-!
# Individual orders in the later range, group 2
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater2
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603)
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526) 1143774 := by
  have q := later_sound
  exact (((((project (u:=37552) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3480) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=274865) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=3937) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=18753) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=1385) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=3359) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=9772) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=78072) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=9639) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=4256) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=32101) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=15605) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=8572) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=8697) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=3539) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=753) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=3025) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=7576) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=5919) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=10176) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=19636) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=7272) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=41032) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=3340) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=2547) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=1522) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=105184) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2271) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=4245) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=2984) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=6912) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=3215) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=5387) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=335945) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=15865) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=208) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=2510) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=379) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=6955) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=5424) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=20937) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=3229) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=4835) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=907) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603)
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526) 538844 := by
  have q := later_sound
  exact (((((project (u:=4029) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=5703) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1842) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=16286) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1434) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=138661) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=1906) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1103) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=5702) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=1213) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=867) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=21233) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=1305) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=5661) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=2404) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1695) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=428) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=299) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1662) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=2368) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=3944) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=2676) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=9366) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=930) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1207) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=295) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=32529) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=2632) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=283) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1096) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=5290) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=6983) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=1763) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=18413) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=1550) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=672) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=874) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=3512) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=203622) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=1106) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=1891) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=1066) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=991) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=19946) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=406) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603)
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526) 87522 := by
  have q := later_sound
  exact (((((project (u:=372) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=553) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1552) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1745) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=485) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=228) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=8251) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=1745) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=674) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check9)).append
              (project (u:=61) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=722) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=10542) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=599) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=1352) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=378) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=1043) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=208) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=546) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=1611) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=311) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=980) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=401) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=285) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=12282) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=2855) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=4289) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=589) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=1350) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=256) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=444) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=543) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=1652) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=1226) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=1497) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=1452) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=17165) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=66) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=1270) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=117) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=1972) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=1393) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=38) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=2364) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=58) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603)
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526) 120586 := by
  have q := later_sound
  exact (((((project (u:=82) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=630) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=221) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=233) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=726) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=821) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=121) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=362) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=45820) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=623) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=92) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=115) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=656) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check14)).append
              (project (u:=694) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=257) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=94) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=734) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=143) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=172) (Blocks.order 6) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=1467) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check24)).append
            ((project (u:=142) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=1190) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=27) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=999) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=59609) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check31)).append
              (project (u:=64) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=221) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=219) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=1232) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=68) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=835) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=943) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check39)).append
            ((project (u:=302) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=161) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=166) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=279) (Blocks.order 6) q check43 (by decide +kernel)).append
              (project (u:=66) (Blocks.order 6) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603)
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526) 22492 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (project (u:=53) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=3234) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=87) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (project (u:=2673) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=2987) (Blocks.order 7) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=68) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=102) (Blocks.order 7) q check20 (by decide +kernel)).append
              (project (u:=3728) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=70) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=77) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=25) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=93) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (project (u:=5398) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((project (u:=172) (Blocks.order 7) q check36 (by decide +kernel)).append
            ((project (u:=57) (Blocks.order 7) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check38))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((project (u:=3668) (Blocks.order 7) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check43)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603)
      (-2898974202267056274416735036722748678717750720905997608917793347372635376300818619329322200587526) 3895 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=205) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=279) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (project (u:=219) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((project (u:=218) (Blocks.order 8) q check9 (by decide +kernel)).append
              (project (u:=275) (Blocks.order 8) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (project (u:=222) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((project (u:=184) (Blocks.order 8) q check14 (by decide +kernel)).append
              (project (u:=191) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (project (u:=231) (Blocks.order 8) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=351) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=228) (Blocks.order 8) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (project (u:=331) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((project (u:=420) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((project (u:=241) (Blocks.order 8) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((project (u:=300) (Blocks.order 8) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater2

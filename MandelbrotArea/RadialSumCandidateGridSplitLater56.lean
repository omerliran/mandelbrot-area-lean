module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater56

/-!
# Individual orders in the later range, group 56
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater56
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611 2069867 := by
  have q := later_sound
  exact (((((project (u:=2825) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=1688) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=19048) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=4587) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=6031) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=34103) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=3512) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=2336) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=173593) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=995) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=186548) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=5492) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=2567) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=194112) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=4129) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=5117) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=864) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=20913) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=3602) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=7125) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=51699) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=3474) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=4782) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=2900) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=428) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=2017) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=21203) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=1054744) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=3167) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=12642) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=6663) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=3867) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=55105) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=23719) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=2499) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=2322) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=13257) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=87930) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=13413) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=2644) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=1913) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=3334) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=16564) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=394) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611 321731 := by
  have q := later_sound
  exact (((((project (u:=13143) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=11361) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1258) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1255) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2926) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2044) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=2022) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=390) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=566) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=10856) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=647) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=96059) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=619) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=3803) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=3778) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=414) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=13182) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=2838) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=3565) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=220) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=547) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=4810) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=1185) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=83) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=395) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=2077) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=2182) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=2172) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1872) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=806) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=2388) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1047) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=26723) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=53048) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=3755) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=961) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=271) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=1731) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=2706) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=14734) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=357) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=14724) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=10103) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=2108) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611 981741 := by
  have q := later_sound
  exact (((((project (u:=852) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1043) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=558) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=324) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=211) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=251) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=711) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=7058) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=1479) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=627) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=912) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=1520) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=5066) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=2563) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=488932) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=735) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=7730) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=1608) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=7562) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=1792) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=106) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=264) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=782) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=4018) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=6437) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=578) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=7367) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=1171) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=401046) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=452) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=4803) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=1253) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=5655) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=2781) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=528) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=2553) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=886) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=194) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=1310) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=686) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=5412) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=1660) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=187) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=78) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611 115334 := by
  have q := later_sound
  exact (((((project (u:=923) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=31609) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=669) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=274) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=628) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=56) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=507) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=377) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=448) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=237) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=483) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=636) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=242) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=923) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=116) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=64) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=47181) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=664) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=252) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=125) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=225) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=267) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=1758) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=203) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=78) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=17) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=1245) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=22219) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=249) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=139) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=863) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=166) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=337) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check36)).append
              (project (u:=403) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=323) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check39)).append
              (project (u:=370) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check41)).append
            ((project (u:=58) (Blocks.order 6) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611 23241 := by
  have q := later_sound
  exact (((((project (u:=2100) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=2335) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=2061) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=1597) (Blocks.order 7) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=471) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=35) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((project (u:=1868) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=2963) (Blocks.order 7) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=2062) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=38) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=1310) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=27) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((project (u:=1117) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=1739) (Blocks.order 7) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (project (u:=22) (Blocks.order 7) q check34 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((project (u:=1575) (Blocks.order 7) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((project (u:=1921) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      697386200584662373146863430850584995569520805003562762994208446750726717603028865292915558223670
      713169997527851479865625255902237715180796801164922078065406364594040214910936915688325505192611 3794 := by
  have q := later_sound
  exact (((((project (u:=107) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=233) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=120) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=174) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((project (u:=89) (Blocks.order 8) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((project (u:=82) (Blocks.order 8) q check11 (by decide +kernel)).append
            (project (u:=127) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((project (u:=96) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((project (u:=47) (Blocks.order 8) q check14 (by decide +kernel)).append
              (project (u:=279) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((project (u:=98) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (project (u:=335) (Blocks.order 8) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=317) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (project (u:=185) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((project (u:=155) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((project (u:=95) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (project (u:=187) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((project (u:=51) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((project (u:=85) (Blocks.order 8) q check31 (by decide +kernel)).append
              (project (u:=341) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((project (u:=126) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((project (u:=197) (Blocks.order 8) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((project (u:=113) (Blocks.order 8) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (project (u:=155) (Blocks.order 8) q check43 (by decide +kernel)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater56

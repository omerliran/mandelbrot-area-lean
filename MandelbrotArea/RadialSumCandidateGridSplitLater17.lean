module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater17

/-!
# Individual orders in the later range, group 17
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater17
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413)
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412) 3112458 := by
  have q := later_sound
  exact (((((project (u:=5884) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=2650) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=3617) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=10647) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=4583) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=2235) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=315067) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=1506) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=2279564) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=6398) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=5678) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=114444) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=33837) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=2557) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=1347) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=5922) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=23354) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=4975) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=65) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check19)).append
              (project (u:=1955) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=8052) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=6083) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=8874) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=4528) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=10686) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=12161) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=15424) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=10834) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=2589) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=34520) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=2204) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=47476) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=6542) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=5184) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=49088) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=1732) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=5619) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=39680) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=2048) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=4297) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=8011) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=541) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413)
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412) 288314 := by
  have q := later_sound
  exact (((((project (u:=1637) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=848) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1531) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=398) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=745) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=29744) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=2802) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=1519) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=3515) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=668) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=816) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=3498) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=3356) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=17058) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=6880) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=560) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=128) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=2438) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=116377) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=2991) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=424) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=2856) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=809) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=4909) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=565) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=9411) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=1974) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=2906) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=1390) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=1595) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=3539) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=33599) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=52) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=6508) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=3538) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=640) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=4396) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=3462) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=3133) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=2070) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=440) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=2518) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=71) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413)
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412) 820727 := by
  have q := later_sound
  exact (((((project (u:=758) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=619) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=170) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=9999) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=915) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=68) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=610) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=2023) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=138) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=1448) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=569) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=516) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=508) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=338) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=9931) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=727022) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=6947) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=825) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=11521) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=1906) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=5968) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=215) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=11851) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=277) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check24)).append
              (project (u:=829) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check26)).append
            ((project (u:=72) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=15385) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=362) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=505) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=2874) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=521) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=1204) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=404) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=815) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=686) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=694) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=706) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=180) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check40)).append
            ((project (u:=141) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=207) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413)
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412) 131886 := by
  have q := later_sound
  exact (((((project (u:=86) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=601) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=1249) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=136) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=80) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=926) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=69) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=205) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=80) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check10)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((project (u:=208) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=627) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=1728) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=77) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=1139) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=970) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((project (u:=1025) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((project (u:=38980) (Blocks.order 6) q check19 (by decide +kernel)).append
              (project (u:=1214) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=62) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=2178) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check23)).append
            ((skip_packet (Blocks.order 6) (selected q check24)).append
              (skip_packet (Blocks.order 6) (selected q check25))))).append
        (((project (u:=108) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check27)).append
              (project (u:=1431) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check29)).append
            ((skip_packet (Blocks.order 6) (selected q check30)).append
              (project (u:=461) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check32)).append
            (skip_packet (Blocks.order 6) (selected q check33))).append
          ((project (u:=20) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=236) (Blocks.order 6) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check36))))).append
        (((skip_packet (Blocks.order 6) (selected q check37)).append
            ((skip_packet (Blocks.order 6) (selected q check38)).append
              (project (u:=76164) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=1376) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((project (u:=450) (Blocks.order 6) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413)
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412) 27937 := by
  have q := later_sound
  exact (((((project (u:=3781) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=3544) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=53) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=62) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (project (u:=68) (Blocks.order 7) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((project (u:=2201) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((project (u:=3436) (Blocks.order 7) q check16 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check17)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (project (u:=1930) (Blocks.order 7) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (project (u:=255) (Blocks.order 7) q check22 (by decide +kernel))).append
          ((project (u:=29) (Blocks.order 7) q check23 (by decide +kernel)).append
            ((project (u:=4902) (Blocks.order 7) q check24 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            ((skip_packet (Blocks.order 7) (selected q check27)).append
              (project (u:=152) (Blocks.order 7) q check28 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((skip_packet (Blocks.order 7) (selected q check30)).append
              (skip_packet (Blocks.order 7) (selected q check31)))))).append
      ((((project (u:=59) (Blocks.order 7) q check32 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check33))).append
          ((skip_packet (Blocks.order 7) (selected q check34)).append
            ((project (u:=63) (Blocks.order 7) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check36))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (project (u:=7266) (Blocks.order 7) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check40)).append
            ((project (u:=136) (Blocks.order 7) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413)
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412) 4257 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=322) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((project (u:=287) (Blocks.order 8) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=244) (Blocks.order 8) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((project (u:=234) (Blocks.order 8) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((project (u:=158) (Blocks.order 8) q check12 (by decide +kernel)).append
            ((project (u:=209) (Blocks.order 8) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((project (u:=116) (Blocks.order 8) q check15 (by decide +kernel)).append
            ((project (u:=185) (Blocks.order 8) q check16 (by decide +kernel)).append
              (project (u:=165) (Blocks.order 8) q check17 (by decide +kernel)))).append
          ((project (u:=210) (Blocks.order 8) q check18 (by decide +kernel)).append
            ((project (u:=134) (Blocks.order 8) q check19 (by decide +kernel)).append
              (project (u:=239) (Blocks.order 8) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((project (u:=455) (Blocks.order 8) q check24 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            ((skip_packet (Blocks.order 8) (selected q check27)).append
              (skip_packet (Blocks.order 8) (selected q check28)))).append
          ((skip_packet (Blocks.order 8) (selected q check29)).append
            ((project (u:=305) (Blocks.order 8) q check30 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check31)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check32)).append
            (skip_packet (Blocks.order 8) (selected q check33))).append
          ((skip_packet (Blocks.order 8) (selected q check34)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (skip_packet (Blocks.order 8) (selected q check36))))).append
        (((skip_packet (Blocks.order 8) (selected q check37)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (project (u:=706) (Blocks.order 8) q check39 (by decide +kernel)))).append
          ((project (u:=288) (Blocks.order 8) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater17

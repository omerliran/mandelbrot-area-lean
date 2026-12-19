module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater36

/-!
# Individual orders in the later range, group 36
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater36
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218)
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493) 866622 := by
  have q := later_sound
  exact (((((project (u:=56495) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=1591) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=710) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=321851) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=4253) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=5801) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=1003) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=5144) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=1556) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=3575) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=6647) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=4855) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=9898) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=7962) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=8465) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=899) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=9596) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=15178) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=5651) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=2891) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=15812) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=14933) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=23900) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=22992) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=16128) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=15625) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=1521) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=1854) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=20952) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=20086) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=15183) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=2094) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=12040) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=5143) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=2257) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=62357) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=5709) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=5442) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=2946) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=1849) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=7137) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=8321) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=108320) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218)
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493) 284146 := by
  have q := later_sound
  exact (((((project (u:=1258) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=154430) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=4900) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2468) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=491) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=271) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=19214) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=1353) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=208) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=517) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=691) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=1859) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=1707) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=1548) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=3673) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=438) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=1531) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=2086) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=7892) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=721) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=2686) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=3966) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=1842) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=2720) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=3594) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=1841) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=1141) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=3561) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=2802) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=2399) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=2529) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=1741) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=26411) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=896) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=2152) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=6265) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=1044) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=656) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=185) (Blocks.order 4) q check38 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check39)))).append
          ((project (u:=1465) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=6560) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=434) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218)
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493) 880601 := by
  have q := later_sound
  exact (((((project (u:=1557) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=813024) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=354) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=21111) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=12108) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=539) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=1410) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=141) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=65) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=145) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=458) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=119) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check12)).append
            ((project (u:=1602) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=204) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check15)).append
            ((skip_packet (Blocks.order 5) (selected q check16)).append
              (project (u:=9) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=779) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check19)).append
              (project (u:=430) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=407) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=438) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=358) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=614) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=12248) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=653) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=571) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=409) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=352) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=4085) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=352) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=2201) (Blocks.order 5) q check32 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check33))).append
          ((project (u:=1134) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=870) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check37)).append
            ((project (u:=21) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=48) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=81) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=799) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=848) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218)
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493) 117447 := by
  have q := later_sound
  exact (((((project (u:=54) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=162) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=1168) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=1152) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=625) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=43140) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=1251) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=14) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=106) (Blocks.order 6) q check8 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check9)))))).append
      ((((project (u:=828) (Blocks.order 6) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((skip_packet (Blocks.order 6) (selected q check12)).append
            ((project (u:=144) (Blocks.order 6) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check14))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            ((skip_packet (Blocks.order 6) (selected q check16)).append
              (skip_packet (Blocks.order 6) (selected q check17)))).append
          ((skip_packet (Blocks.order 6) (selected q check18)).append
            ((skip_packet (Blocks.order 6) (selected q check19)).append
              (project (u:=102) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check21)).append
            (skip_packet (Blocks.order 6) (selected q check22))).append
          ((skip_packet (Blocks.order 6) (selected q check23)).append
            ((skip_packet (Blocks.order 6) (selected q check24)).append
              (project (u:=928) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=32) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check27)).append
              (skip_packet (Blocks.order 6) (selected q check28)))).append
          ((skip_packet (Blocks.order 6) (selected q check29)).append
            ((project (u:=445) (Blocks.order 6) q check30 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check31)))))).append
      ((((project (u:=305) (Blocks.order 6) q check32 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check33))).append
          ((skip_packet (Blocks.order 6) (selected q check34)).append
            ((project (u:=49) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=886) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check37)).append
            ((project (u:=65477) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=563) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=16) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check41)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218)
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493) 19962 := by
  have q := later_sound
  exact (((((project (u:=3976) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=2448) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (project (u:=2151) (Blocks.order 7) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((project (u:=85) (Blocks.order 7) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((project (u:=4194) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (skip_packet (Blocks.order 7) (selected q check17)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (project (u:=57) (Blocks.order 7) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            ((skip_packet (Blocks.order 7) (selected q check27)).append
              (skip_packet (Blocks.order 7) (selected q check28)))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((skip_packet (Blocks.order 7) (selected q check30)).append
              (skip_packet (Blocks.order 7) (selected q check31)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check32)).append
            (skip_packet (Blocks.order 7) (selected q check33))).append
          ((skip_packet (Blocks.order 7) (selected q check34)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (project (u:=252) (Blocks.order 7) q check36 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((project (u:=6653) (Blocks.order 7) q check38 (by decide +kernel)).append
              (project (u:=146) (Blocks.order 7) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check40)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (skip_packet (Blocks.order 7) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218)
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493) 3068 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=332) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=125) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=422) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((project (u:=168) (Blocks.order 8) q check5 (by decide +kernel)).append
            (project (u:=248) (Blocks.order 8) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (project (u:=258) (Blocks.order 8) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((project (u:=425) (Blocks.order 8) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17)))).append
          ((skip_packet (Blocks.order 8) (selected q check18)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (skip_packet (Blocks.order 8) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((skip_packet (Blocks.order 8) (selected q check24)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            ((skip_packet (Blocks.order 8) (selected q check27)).append
              (skip_packet (Blocks.order 8) (selected q check28)))).append
          ((project (u:=209) (Blocks.order 8) q check29 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check30)).append
              (skip_packet (Blocks.order 8) (selected q check31)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check32)).append
            (skip_packet (Blocks.order 8) (selected q check33))).append
          ((skip_packet (Blocks.order 8) (selected q check34)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (skip_packet (Blocks.order 8) (selected q check36))))).append
        (((skip_packet (Blocks.order 8) (selected q check37)).append
            ((project (u:=654) (Blocks.order 8) q check38 (by decide +kernel)).append
              (project (u:=227) (Blocks.order 8) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check40)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater36

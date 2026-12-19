module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater15

/-!
# Individual orders in the later range, group 15
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater15
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511)
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990) 3957277 := by
  have q := later_sound
  exact (((((project (u:=4996) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=10678) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=5528) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=2967) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=2967066) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=51922) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=5428) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=2053) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=112836) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=734) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=13421) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=3056) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=1697) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=2254) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=9532) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=40660) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=21118) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=3679) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=13494) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=2969) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=1667) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=20352) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=12071) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=6353) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=11804) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=401538) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=10915) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=6950) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=7413) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=5318) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=3548) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=106202) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=3688) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=40010) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=1330) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=18974) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=9853) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=784) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=4920) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check39)).append
              (project (u:=2927) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=1863) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=2098) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=611) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511)
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990) 560141 := by
  have q := later_sound
  exact (((((project (u:=202305) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=2792) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=30865) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=3063) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=441) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=3255) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=491) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=8126) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=504) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=416) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1990) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=3147) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=631) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=833) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1395) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=10049) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1698) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=1664) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=26792) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=166) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=2634) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=1682) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=946) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=3045) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=27691) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=657) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=7603) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=732) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1741) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=3421) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=320) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=8833) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=1090) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=3563) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=471) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=1885) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=1168) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=23833) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=2263) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=9363) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=7185) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=147523) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=1812) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511)
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990) 91890 := by
  have q := later_sound
  exact (((((project (u:=2755) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=595) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=89) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=235) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=437) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=227) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=441) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=2676) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=608) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=12838) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=434) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=142) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=228) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check13)).append
            ((project (u:=1974) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=1002) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=977) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=117) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=1608) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=97) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=390) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=96) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=12828) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=1798) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=2040) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=59) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=1832) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=84) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=275) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=13560) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=2422) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=543) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=412) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=447) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=1858) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=311) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=1623) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=658) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=10590) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=8195) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=2142) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=272) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=1593) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=382) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511)
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990) 198993 := by
  have q := later_sound
  exact (((((project (u:=1119) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=248) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=723) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=1349) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=664) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=177) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((project (u:=110) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=684) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=1033) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=918) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=63873) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=142) (Blocks.order 6) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check15))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((project (u:=246) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=982) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=67405) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=100) (Blocks.order 6) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check21))))))).append
    (((((project (u:=720) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=284) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=64) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=682) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=111) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=164) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check28)).append
              (project (u:=1135) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=281) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=764) (Blocks.order 6) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            (project (u:=256) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=821) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=1321) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=49466) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=591) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=361) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=704) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=671) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=172) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=652) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511)
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990) 28806 := by
  have q := later_sound
  exact (((((project (u:=90) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=57) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((project (u:=183) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=4654) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=57) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=60) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=55) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=3647) (Blocks.order 7) q check11 (by decide +kernel)).append
            (project (u:=59) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=58) (Blocks.order 7) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((project (u:=63) (Blocks.order 7) q check17 (by decide +kernel)).append
              (project (u:=5187) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((project (u:=118) (Blocks.order 7) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((project (u:=96) (Blocks.order 7) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((project (u:=3939) (Blocks.order 7) q check28 (by decide +kernel)).append
              (project (u:=69) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (project (u:=4287) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((project (u:=77) (Blocks.order 7) q check35 (by decide +kernel)).append
            ((project (u:=2698) (Blocks.order 7) q check36 (by decide +kernel)).append
              (project (u:=80) (Blocks.order 7) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((project (u:=3272) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511)
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990) 5567 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=699) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((project (u:=294) (Blocks.order 8) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((project (u:=500) (Blocks.order 8) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((project (u:=449) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (project (u:=520) (Blocks.order 8) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=564) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((project (u:=262) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((project (u:=231) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (project (u:=379) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((project (u:=241) (Blocks.order 8) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((project (u:=137) (Blocks.order 8) q check36 (by decide +kernel)).append
              (project (u:=366) (Blocks.order 8) q check37 (by decide +kernel))))).append
        (((project (u:=245) (Blocks.order 8) q check38 (by decide +kernel)).append
            ((project (u:=257) (Blocks.order 8) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((project (u:=423) (Blocks.order 8) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater15

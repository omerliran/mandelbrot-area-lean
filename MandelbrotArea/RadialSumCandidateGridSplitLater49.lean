module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater49

/-!
# Individual orders in the later range, group 49
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater49
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693 2462504 := by
  have q := later_sound
  exact (((((project (u:=8846) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=10661) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=28905) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=4476) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=3973) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=4535) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=16064) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=10386) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=3454) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=7606) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=2565) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=1493) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=5508) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=51426) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=759) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=19703) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=720) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=146) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=1707) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=13822) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=21552) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=18994) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=9484) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=209251) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=2980) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=44486) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=2344) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=8812) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2898) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=1641174) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=3835) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=4800) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=1260) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=9834) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=992) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=5092) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=4253) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=244930) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=7544) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=15607) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=1187) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=1252) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=3011) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=177) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693 338877 := by
  have q := later_sound
  exact (((((project (u:=1540) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1865) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=2903) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=881) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=17796) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1018) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=1504) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=796) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=4388) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=521) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1650) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=759) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=1054) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=2717) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1083) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=345) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=93395) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=5405) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=17111) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=1253) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=4959) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=950) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=1283) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1793) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=295) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=6469) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=2121) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=929) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1346) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=17391) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=2300) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1385) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=100463) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1349) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=2485) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=13461) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=352) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=697) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=1612) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1505) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=355) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=5476) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=11164) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=753) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693 586902 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 5) (selected q check0)).append
            (skip_packet (Blocks.order 5) (selected q check1))).append
          ((project (u:=1011) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=29) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1582) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=32) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=71) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=8194) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=405) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check9)).append
              (project (u:=168) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=1066) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=5011) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=818) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=1919) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=13706) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=5520) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=510924) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=2063) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=599) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=647) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=1106) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=375) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=158) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=1271) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=136) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=252) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=138) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=6337) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=5915) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=192) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=8420) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=220) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=134) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=812) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=397) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=2004) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=942) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=98) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=895) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=1172) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=438) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=1673) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=52) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693 74081 := by
  have q := later_sound
  exact (((((project (u:=268) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=142) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=207) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=222) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((project (u:=22) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=757) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=57) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=95) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=1580) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=29717) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=698) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=46) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=1063) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=48) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=56) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=854) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=415) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=618) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (skip_packet (Blocks.order 6) (selected q check23))).append
          ((project (u:=61) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=702) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=336) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=493) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=431) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check30)).append
            ((project (u:=933) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=351) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=338) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=69) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=521) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=407) (Blocks.order 6) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check37))))).append
        (((project (u:=55) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=219) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=642) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=31499) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=126) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=33) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693 15285 := by
  have q := later_sound
  exact (((((project (u:=84) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=31) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=38) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((project (u:=2470) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=102) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=1528) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((project (u:=2511) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((project (u:=1469) (Blocks.order 7) q check17 (by decide +kernel)).append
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
              (project (u:=2467) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (project (u:=2661) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((project (u:=40) (Blocks.order 7) q check36 (by decide +kernel)).append
              (project (u:=28) (Blocks.order 7) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (project (u:=1856) (Blocks.order 7) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940
      514381126377625079773458720671293394521514946538276647713706579813931404560387529668281495552693 3230 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=164) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((project (u:=236) (Blocks.order 8) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((project (u:=188) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((project (u:=255) (Blocks.order 8) q check14 (by decide +kernel)).append
              (project (u:=115) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((project (u:=215) (Blocks.order 8) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=250) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=151) (Blocks.order 8) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((project (u:=301) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (project (u:=219) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((project (u:=255) (Blocks.order 8) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((project (u:=152) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((project (u:=170) (Blocks.order 8) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (project (u:=101) (Blocks.order 8) q check40 (by decide +kernel)))).append
          ((project (u:=241) (Blocks.order 8) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (project (u:=217) (Blocks.order 8) q check43 (by decide +kernel)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater49

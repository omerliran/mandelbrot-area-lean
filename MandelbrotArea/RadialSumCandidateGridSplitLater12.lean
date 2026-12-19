module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater12

/-!
# Individual orders in the later range, group 12
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater12
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497)
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150) 2843748 := by
  have q := later_sound
  exact (((((project (u:=10637) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=4840) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=913) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=39999) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1847) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=5983) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=37524) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=19521) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=5605) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=10435) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=8785) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=1779) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=1091) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=2605) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=6808) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=31202) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=4964) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=934) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=1707) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=43664) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=2825) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=33782) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=9243) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=3519) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=1472) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=11626) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=3332) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=40639) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=1468) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=2350726) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=34594) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=7083) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=6639) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=2893) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=25697) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=5219) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=1287) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=1187) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=10749) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=580) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=8235) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=5119) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=29654) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=5337) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497)
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150) 599816 := by
  have q := later_sound
  exact (((((project (u:=1465) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=551) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 4) (selected q check2)).append
            ((project (u:=2430) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=608) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1284) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=3630) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1642) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1764) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=8659) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=2828) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=2807) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=171775) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=3021) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=671) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=3674) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=2657) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=1955) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1694) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=3460) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=3419) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=10839) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=941) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=746) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=531) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=1230) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=2840) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=2271) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=307) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=2072) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=30058) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1511) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=608) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=513) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=2676) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=1923) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=294528) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=2286) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=4980) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1051) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=582) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=4380) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=939) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=12010) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497)
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150) 127693 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 5) (selected q check0)).append
            (project (u:=151) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=11966) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=232) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=101) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=130) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=314) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=12740) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=419) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=634) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=148) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=1908) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=13318) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=257) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=359) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=579) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=437) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=703) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=12321) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=553) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=406) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=922) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=267) (Blocks.order 5) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check23))).append
          ((project (u:=11735) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=129) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=303) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=486) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=10817) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=185) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=4222) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=281) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=7397) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=134) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=369) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=376) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=409) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=12543) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=6757) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=9883) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=361) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=210) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=991) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=1240) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497)
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150) 92199 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=1374) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=2425) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=67921) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=768) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=1461) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=783) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=2090) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check13)).append
            ((project (u:=675) (Blocks.order 6) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check15))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((project (u:=147) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=912) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=734) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (skip_packet (Blocks.order 6) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=747) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=681) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=665) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=1942) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((project (u:=354) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=177) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=1849) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            (project (u:=545) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=492) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=485) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=1246) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=1046) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=825) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=799) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check41)).append
            ((project (u:=1056) (Blocks.order 6) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497)
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150) 10710 := by
  have q := later_sound
  exact (((((project (u:=126) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=83) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=197) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=5213) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=58) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (project (u:=59) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((project (u:=58) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (project (u:=116) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((project (u:=54) (Blocks.order 7) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=55) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((project (u:=55) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=4199) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=54) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (project (u:=75) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (project (u:=74) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((project (u:=143) (Blocks.order 7) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((project (u:=91) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497)
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150) 1356 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((project (u:=318) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((project (u:=305) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=199) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((project (u:=249) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (project (u:=285) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater12

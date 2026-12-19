module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater13

/-!
# Individual orders in the later range, group 13
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater13
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150)
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793) 1212765 := by
  have q := later_sound
  exact (((((project (u:=120540) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3648) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=26089) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=7201) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=8646) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=2724) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check6)).append
              (skip_packet (Blocks.order 3) (selected q check7)))).append
          ((project (u:=97) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=30) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=3684) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=12426) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=17130) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=936) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=12509) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=50511) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=3743) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=8373) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=1656) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=10323) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=3080) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=572476) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=9378) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=2770) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=1827) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=11898) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=1314) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=4432) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=26006) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=9721) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=3580) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=350) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=2248) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=2543) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=116291) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=1440) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=4110) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=4762) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=11791) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=3270) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=2319) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=118491) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=3487) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=2426) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=2489) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150)
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793) 441494 := by
  have q := later_sound
  exact (((((project (u:=681) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=3408) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=2417) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2701) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1702) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=57) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 4) (selected q check6)).append
              (skip_packet (Blocks.order 4) (selected q check7)))).append
          ((skip_packet (Blocks.order 4) (selected q check8)).append
            ((skip_packet (Blocks.order 4) (selected q check9)).append
              (project (u:=255) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1820) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=2153) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=2028) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=2414) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=5118) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1073) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=10241) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=25732) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=1141) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=728) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=34753) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=488) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1254) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=797) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=696) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=28836) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=858) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=4561) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1761) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=3953) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=236906) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=5765) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=6382) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=325) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=544) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=9508) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=588) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=15339) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=582) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=5669) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=801) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=627) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=7964) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=8868) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150)
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793) 1233386 := by
  have q := later_sound
  exact (((((project (u:=558) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=692) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=499) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=215) (Blocks.order 5) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check4))))).append
        (((project (u:=13653) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=3159) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=2303) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=1121348) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=19054) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=1774) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 5) (selected q check11)).append
            (project (u:=122) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=7400) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=107) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=642) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=107) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=963) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=1321) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=2183) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=2078) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=1591) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1796) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=2150) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=2300) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=1517) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=1931) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=70) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=801) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=481) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=224) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=29328) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=714) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=294) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=520) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=952) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=1184) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check37)).append
              (project (u:=1359) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=581) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=3296) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=906) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=1043) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=974) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=1196) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150)
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793) 108395 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=98) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=124) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=39) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=860) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=1428) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=92660) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=251) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=2028) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=166) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check11)).append
            (project (u:=39) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=1946) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=123) (Blocks.order 6) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check15))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((skip_packet (Blocks.order 6) (selected q check17)).append
              (project (u:=555) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=953) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=547) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=525) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=167) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=558) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=413) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=210) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=328) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((skip_packet (Blocks.order 6) (selected q check28)).append
              (project (u:=111) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=946) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=1779) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=1262) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            ((skip_packet (Blocks.order 6) (selected q check34)).append
              (skip_packet (Blocks.order 6) (selected q check35)))).append
          ((project (u:=15) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check37)).append
              (project (u:=36) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check39)).append
            ((project (u:=133) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=95) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check42)).append
            ((skip_packet (Blocks.order 6) (selected q check43)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150)
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793) 20478 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((project (u:=59) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=113) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=9227) (Blocks.order 7) q check6 (by decide +kernel)).append
              (project (u:=178) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((project (u:=148) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=4912) (Blocks.order 7) q check9 (by decide +kernel)).append
              (project (u:=66) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((project (u:=216) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=97) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((project (u:=4977) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((project (u:=314) (Blocks.order 7) q check31 (by decide +kernel)).append
              (project (u:=171) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((skip_packet (Blocks.order 7) (selected q check36)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (skip_packet (Blocks.order 7) (selected q check38))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((skip_packet (Blocks.order 7) (selected q check43)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2368540984619549959941037936496060211487026484246404184642636533747906150329774092466754027515150)
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793) 3901 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=288) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=1069) (Blocks.order 8) q check6 (by decide +kernel)).append
              (project (u:=359) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=603) (Blocks.order 8) q check8 (by decide +kernel)).append
            ((project (u:=245) (Blocks.order 8) q check9 (by decide +kernel)).append
              (project (u:=253) (Blocks.order 8) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((project (u:=287) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((project (u:=497) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((skip_packet (Blocks.order 8) (selected q check36)).append
            ((project (u:=300) (Blocks.order 8) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater13

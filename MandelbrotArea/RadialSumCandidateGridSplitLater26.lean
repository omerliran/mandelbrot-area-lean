module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater26

/-!
# Individual orders in the later range, group 26
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater26
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267)
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590) 691447 := by
  have q := later_sound
  exact (((((project (u:=36312) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=122516) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=2733) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=38702) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=4368) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=1524) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=39995) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=2269) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=19562) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=1205) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=15756) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=12227) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=7304) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=88322) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=4417) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=11605) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=4608) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=3390) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=6142) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=1170) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=1665) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=1965) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=112062) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=1907) (Blocks.order 3) q check23 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check24))))).append
        (((project (u:=3209) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=87) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=1023) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=705) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=2229) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=2159) (Blocks.order 3) q check30 (by decide +kernel)).append
            (project (u:=1805) (Blocks.order 3) q check31 (by decide +kernel))).append
          ((project (u:=780) (Blocks.order 3) q check32 (by decide +kernel)).append
            ((project (u:=1815) (Blocks.order 3) q check33 (by decide +kernel)).append
              (project (u:=1756) (Blocks.order 3) q check34 (by decide +kernel))))).append
        (((project (u:=2252) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=420) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=4873) (Blocks.order 3) q check37 (by decide +kernel)))).append
          ((project (u:=3351) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=122843) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=414) (Blocks.order 3) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267)
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590) 503671 := by
  have q := later_sound
  exact (((((project (u:=12353) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=339) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=3785) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=3965) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2329) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=3824) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=2409) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=2487) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=9058) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=1674) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=1240) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=1857) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=4555) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=1043) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=23219) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=1172) (Blocks.order 4) q check15 (by decide +kernel)).append
            (project (u:=9821) (Blocks.order 4) q check16 (by decide +kernel))).append
          ((project (u:=6916) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=1162) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=461) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=300) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=267) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=6352) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=536) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=41173) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=14684) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=4796) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=234881) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=2865) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=544) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=532) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=2300) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=20469) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=6345) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=604) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=10876) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=974) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=10997) (Blocks.order 4) q check37 (by decide +kernel)))).append
          ((project (u:=41106) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=482) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=8919) (Blocks.order 4) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267)
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590) 1738288 := by
  have q := later_sound
  exact (((((project (u:=1222) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1049) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=832) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=536) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=569) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1802) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=753) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=1934) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=699) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=23711) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=1044) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=478) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=468) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=726) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=4013) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=430) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=1740) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=349) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=748) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=2028) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=23709) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=2630) (Blocks.order 5) q check21 (by decide +kernel))).append
          ((project (u:=6643) (Blocks.order 5) q check22 (by decide +kernel)).append
            ((project (u:=1606792) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=34176) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=618) (Blocks.order 5) q check25 (by decide +kernel)).append
            (project (u:=1239) (Blocks.order 5) q check26 (by decide +kernel))).append
          ((project (u:=1093) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=385) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=3291) (Blocks.order 5) q check29 (by decide +kernel)))))).append
      ((((project (u:=412) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=2820) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=1271) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((project (u:=693) (Blocks.order 5) q check33 (by decide +kernel)).append
              (project (u:=767) (Blocks.order 5) q check34 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check35)).append
            ((project (u:=622) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=2667) (Blocks.order 5) q check37 (by decide +kernel)))).append
          ((project (u:=300) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=1902) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=1127) (Blocks.order 5) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267)
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590) 187428 := by
  have q := later_sound
  exact (((((project (u:=112) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=162) (Blocks.order 6) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((project (u:=855) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=563) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=2222) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=250) (Blocks.order 6) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((project (u:=830) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check13)).append
              (project (u:=308) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=124) (Blocks.order 6) q check15 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check16))).append
          ((project (u:=114) (Blocks.order 6) q check17 (by decide +kernel)).append
            ((project (u:=108) (Blocks.order 6) q check18 (by decide +kernel)).append
              (project (u:=103360) (Blocks.order 6) q check19 (by decide +kernel))))))).append
    (((((project (u:=1167) (Blocks.order 6) q check20 (by decide +kernel)).append
            (project (u:=254) (Blocks.order 6) q check21 (by decide +kernel))).append
          ((project (u:=1883) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=1251) (Blocks.order 6) q check23 (by decide +kernel)).append
              (project (u:=1795) (Blocks.order 6) q check24 (by decide +kernel))))).append
        (((project (u:=2655) (Blocks.order 6) q check25 (by decide +kernel)).append
            (project (u:=312) (Blocks.order 6) q check26 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=833) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=1281) (Blocks.order 6) q check29 (by decide +kernel)))))).append
      ((((project (u:=144) (Blocks.order 6) q check30 (by decide +kernel)).append
            (project (u:=172) (Blocks.order 6) q check31 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check32)).append
            ((project (u:=1038) (Blocks.order 6) q check33 (by decide +kernel)).append
              (project (u:=237) (Blocks.order 6) q check34 (by decide +kernel))))).append
        (((project (u:=63519) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=1349) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=279) (Blocks.order 6) q check37 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check38)).append
            ((project (u:=133) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=118) (Blocks.order 6) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267)
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590) 32023 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=4053) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((project (u:=41) (Blocks.order 7) q check7 (by decide +kernel)).append
            ((project (u:=198) (Blocks.order 7) q check8 (by decide +kernel)).append
              (project (u:=322) (Blocks.order 7) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (project (u:=212) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            (skip_packet (Blocks.order 7) (selected q check16))).append
          ((skip_packet (Blocks.order 7) (selected q check17)).append
            ((skip_packet (Blocks.order 7) (selected q check18)).append
              (project (u:=4793) (Blocks.order 7) q check19 (by decide +kernel))))))).append
    (((((project (u:=102) (Blocks.order 7) q check20 (by decide +kernel)).append
            (project (u:=333) (Blocks.order 7) q check21 (by decide +kernel))).append
          ((project (u:=5986) (Blocks.order 7) q check22 (by decide +kernel)).append
            ((project (u:=64) (Blocks.order 7) q check23 (by decide +kernel)).append
              (project (u:=122) (Blocks.order 7) q check24 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check25)).append
            (project (u:=5802) (Blocks.order 7) q check26 (by decide +kernel))).append
          ((project (u:=121) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=6125) (Blocks.order 7) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check29)))))).append
      ((((project (u:=69) (Blocks.order 7) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check31))).append
          ((project (u:=151) (Blocks.order 7) q check32 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check33)).append
              (project (u:=61) (Blocks.order 7) q check34 (by decide +kernel))))).append
        (((project (u:=3298) (Blocks.order 7) q check35 (by decide +kernel)).append
            ((project (u:=111) (Blocks.order 7) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check37)))).append
          ((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (project (u:=59) (Blocks.order 7) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267)
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590) 6141 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=300) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((project (u:=294) (Blocks.order 8) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            (skip_packet (Blocks.order 8) (selected q check16))).append
          ((skip_packet (Blocks.order 8) (selected q check17)).append
            ((project (u:=222) (Blocks.order 8) q check18 (by decide +kernel)).append
              (project (u:=367) (Blocks.order 8) q check19 (by decide +kernel))))))).append
    (((((project (u:=847) (Blocks.order 8) q check20 (by decide +kernel)).append
            (project (u:=325) (Blocks.order 8) q check21 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check22)).append
            ((project (u:=489) (Blocks.order 8) q check23 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check24))))).append
        (((project (u:=1199) (Blocks.order 8) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check26))).append
          ((skip_packet (Blocks.order 8) (selected q check27)).append
            ((project (u:=335) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))))).append
      ((((project (u:=695) (Blocks.order 8) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check31))).append
          ((skip_packet (Blocks.order 8) (selected q check32)).append
            ((skip_packet (Blocks.order 8) (selected q check33)).append
              (project (u:=722) (Blocks.order 8) q check34 (by decide +kernel))))).append
        (((project (u:=165) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((project (u:=181) (Blocks.order 8) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check37)))).append
          ((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater26

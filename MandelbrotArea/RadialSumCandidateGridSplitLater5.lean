module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater5

/-!
# Individual orders in the later range, group 5
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater5
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491)
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183) 3938987 := by
  have q := later_sound
  exact (((((project (u:=6757) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=1715) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=27248) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=320316) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1527) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=8852) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=11270) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=5812) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=3587) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=23556) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=1524) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=6912) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=8034) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=1738) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=42288) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=2773087) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=3758) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=7558) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=2433) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=6491) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=27257) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=4813) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=14587) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=4826) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=2117) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=3444) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=91998) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=22017) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=973) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=11283) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=1553) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=32) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=793) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=1493) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=2820) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=15731) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=3001) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=35530) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=7095) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=2251) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=389091) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=5226) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=3512) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=4505) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=18576) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491)
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183) 347648 := by
  have q := later_sound
  exact (((((project (u:=1182) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=789) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=6422) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=262) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=19237) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=810) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=17971) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1411) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=273) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=1857) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=10026) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1460) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=2986) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=489) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=2694) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=497) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=456) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=4631) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=161152) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=552) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=4933) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=694) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=2286) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=29274) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=7851) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=480) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=7466) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=6701) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1094) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1409) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=91) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 4) (selected q check31)).append
              (skip_packet (Blocks.order 4) (selected q check32)))))).append
      ((((project (u:=134) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=674) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=1781) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=4137) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=9460) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=2986) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=657) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=624) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=24190) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=644) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=2494) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=2431) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491)
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183) 1014721 := by
  have q := later_sound
  exact (((((project (u:=83) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=2068) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=423) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=2840) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=960) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1171) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=1307) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=930) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=269) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=596) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=992) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=1890) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=215) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=13451) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=613) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=296) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check16)).append
            ((project (u:=879) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=8958) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=8774) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=559) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=566) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=259) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=2554) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=828) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=792) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=833) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=1252) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=7968) (Blocks.order 5) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check29)))).append
          ((project (u:=2709) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=926429) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=3916) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=1097) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=10003) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=362) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=538) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=1232) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=278) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=1954) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=1288) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=65) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=1335) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=744) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=445) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491)
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183) 140843 := by
  have q := later_sound
  exact (((((project (u:=115) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=346) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=81) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=303) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=192) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=420) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=312) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=162) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=68399) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (project (u:=183) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=181) (Blocks.order 6) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check12))).append
          ((project (u:=1484) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=47) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=853) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=689) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=789) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((project (u:=982) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=1038) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=107) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=1192) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check24)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=118) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=1781) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check28)).append
              (project (u:=133) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=1023) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=971) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=728) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=837) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=55389) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=67) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=108) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check37)).append
              (project (u:=915) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((project (u:=208) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=255) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=259) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=57) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=119) (Blocks.order 6) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491)
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183) 25970 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=26) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=5855) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (project (u:=52) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=62) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=61) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((project (u:=59) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=65) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=4577) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=69) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((project (u:=189) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=95) (Blocks.order 7) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((project (u:=4537) (Blocks.order 7) q check31 (by decide +kernel)).append
              (project (u:=56) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((project (u:=2669) (Blocks.order 7) q check33 (by decide +kernel)).append
            ((project (u:=2896) (Blocks.order 7) q check34 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 7) q check35 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check36)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (project (u:=90) (Blocks.order 7) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((project (u:=4555) (Blocks.order 7) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check43)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2766921111790001451678844725293764269330894012015783355962156022646476386143545784087148364821491)
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183) 4568 := by
  have q := later_sound
  exact (((((project (u:=242) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (project (u:=235) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=596) (Blocks.order 8) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (project (u:=280) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (project (u:=430) (Blocks.order 8) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=257) (Blocks.order 8) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((project (u:=250) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((project (u:=430) (Blocks.order 8) q check31 (by decide +kernel)).append
              (project (u:=288) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((project (u:=359) (Blocks.order 8) q check33 (by decide +kernel)).append
            ((project (u:=528) (Blocks.order 8) q check34 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((project (u:=268) (Blocks.order 8) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((project (u:=405) (Blocks.order 8) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater5

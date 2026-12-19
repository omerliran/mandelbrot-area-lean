module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater48

/-!
# Individual orders in the later range, group 48
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater48
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940 966705 := by
  have q := later_sound
  exact (((((project (u:=955) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=355) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=14918) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=76539) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=4197) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=12351) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=2764) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=2714) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=138151) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=2824) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=4124) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=7554) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=7049) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=8114) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=32689) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=6016) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=2293) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=2403) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=67711) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=1207) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=5205) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=6959) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=7725) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=291711) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=6424) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=20561) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=2150) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=2305) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=28153) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=1632) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=15152) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=460) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=9464) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=1538) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=28274) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=12543) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=3010) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=10957) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=16157) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=3053) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=75073) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=7200) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=8987) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=334) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=6750) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940 283682 := by
  have q := later_sound
  exact (((((project (u:=2557) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=4396) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1720) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=11175) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=632) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=3491) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=670) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=5136) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=189) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=14272) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=604) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=543) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=1306) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=1697) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=4333) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=2227) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=3919) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=579) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=5617) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=2371) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=5392) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=1693) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=1053) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=27976) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1085) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=1927) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=2198) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=1090) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=3472) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=900) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=136969) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=3850) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=3379) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1647) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=744) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=3438) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=1491) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=2272) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=2436) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=709) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=7326) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=1869) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=1048) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=762) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=1522) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940 65335 := by
  have q := later_sound
  exact (((((project (u:=3676) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=12139) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=3747) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=2650) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1215) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=2295) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=536) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=1098) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=777) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=435) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=782) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=394) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=440) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=5311) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=493) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=1869) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=499) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=1571) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=594) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=704) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=565) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=554) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1138) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=942) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=1889) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=176) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=168) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=472) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=191) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=211) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=407) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=13120) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=140) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=385) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=277) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=339) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=279) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=226) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=1119) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=226) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=970) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=316) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check42)).append
            ((skip_packet (Blocks.order 5) (selected q check43)).append
              (skip_packet (Blocks.order 5) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940 51306 := by
  have q := later_sound
  exact (((((project (u:=988) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=821) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=615) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=337) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=378) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=91) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=72) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=1533) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=71) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=306) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((project (u:=118) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((skip_packet (Blocks.order 6) (selected q check19)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (project (u:=650) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=117) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=309) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=266) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (skip_packet (Blocks.order 6) (selected q check26))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=69) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((project (u:=426) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=1345) (Blocks.order 6) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            ((skip_packet (Blocks.order 6) (selected q check34)).append
              (skip_packet (Blocks.order 6) (selected q check35)))).append
          ((skip_packet (Blocks.order 6) (selected q check36)).append
            ((skip_packet (Blocks.order 6) (selected q check37)).append
              (project (u:=117) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check39)).append
            ((skip_packet (Blocks.order 6) (selected q check40)).append
              (project (u:=39) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check42)).append
            ((project (u:=42638) (Blocks.order 6) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940 9491 := by
  have q := later_sound
  exact (((((project (u:=2999) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=48) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=107) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (project (u:=2443) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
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
            ((project (u:=3894) (Blocks.order 7) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463
      422313820761268137516659109316538454226659365220470720317123481678623106972010499663868788443940 1741 := by
  have q := later_sound
  exact (((((project (u:=249) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=409) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((project (u:=175) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (project (u:=187) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((project (u:=170) (Blocks.order 8) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((project (u:=551) (Blocks.order 8) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater48

module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater47

/-!
# Individual orders in the later range, group 47
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater47
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463 3050597 := by
  have q := later_sound
  exact (((((project (u:=3306) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=12664) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=25288) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=3295) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=22422) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=8757) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=9362) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=2588) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=6537) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=36601) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=2366014) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=1467) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=5617) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=6044) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=32306) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=1847) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=6183) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=1547) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=11017) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=60026) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=3311) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=2245) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=63972) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=6365) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=4058) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=3543) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=6428) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=3386) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=87867) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=2470) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=14456) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=8141) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=62414) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=2595) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=80463) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=5228) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=1638) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=2425) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=3826) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=2821) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=1095) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=2458) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=451) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=55913) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=140) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463 372511 := by
  have q := later_sound
  exact (((((project (u:=378) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1949) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=2535) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=5897) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=5981) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1935) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=2149) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=412) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1919) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=2599) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=648) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=222449) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=829) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=3159) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1287) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1670) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1794) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=655) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=3704) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=392) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=8529) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=3721) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=5587) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=18196) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=400) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=9930) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=1088) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=7083) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=252) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=5661) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=7058) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1017) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=3875) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=4502) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=5358) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=609) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=6100) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=162) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=5387) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=9315) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((skip_packet (Blocks.order 4) (selected q check40)).append
              (project (u:=257) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=63) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=5943) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=77) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463 773624 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 5) (selected q check0)).append
            (project (u:=869) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=160) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=764) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=988) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1194) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check6)).append
              (project (u:=42) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=9876) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=359) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=265) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=376) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=14243) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=8368) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=219) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=533) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=139) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=373) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=244) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=898) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=914) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=1150) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1046) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=1623) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=398) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=669) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=288) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=1038) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=628) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=683) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=633) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=433) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=926) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=1184) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=634) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=392) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=765) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=296) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=1166) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=817) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=9952) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=2052) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=704161) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=1708) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=158) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463 125187 := by
  have q := later_sound
  exact (((((project (u:=51037) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=765) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=567) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=40) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=90) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=504) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=530) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (project (u:=839) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=1278) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=1441) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=402) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=717) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=119) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((project (u:=75) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((project (u:=63) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (skip_packet (Blocks.order 6) (selected q check21))))))).append
    (((((project (u:=79) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=130) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check24)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=488) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((skip_packet (Blocks.order 6) (selected q check28)).append
              (project (u:=73) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check30)).append
            ((project (u:=35) (Blocks.order 6) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            ((skip_packet (Blocks.order 6) (selected q check34)).append
              (skip_packet (Blocks.order 6) (selected q check35)))).append
          ((skip_packet (Blocks.order 6) (selected q check36)).append
            ((skip_packet (Blocks.order 6) (selected q check37)).append
              (skip_packet (Blocks.order 6) (selected q check38))))).append
        (((skip_packet (Blocks.order 6) (selected q check39)).append
            ((project (u:=970) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=89) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=876) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=63706) (Blocks.order 6) q check43 (by decide +kernel)).append
              (project (u:=274) (Blocks.order 6) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463 15014 := by
  have q := later_sound
  exact (((((project (u:=5261) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=158) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (project (u:=122) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((project (u:=68) (Blocks.order 7) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((project (u:=64) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((project (u:=55) (Blocks.order 7) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((project (u:=3014) (Blocks.order 7) q check17 (by decide +kernel)).append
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
            ((project (u:=2231) (Blocks.order 7) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((project (u:=4041) (Blocks.order 7) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620
      287172454559127107697075834206354353571266978410965547286981674794198895912983686630748466585463 2347 := by
  have q := later_sound
  exact (((((project (u:=519) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=177) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=193) (Blocks.order 8) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((project (u:=300) (Blocks.order 8) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((project (u:=151) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((skip_packet (Blocks.order 8) (selected q check36)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((project (u:=115) (Blocks.order 8) q check39 (by decide +kernel)).append
            ((project (u:=128) (Blocks.order 8) q check40 (by decide +kernel)).append
              (project (u:=205) (Blocks.order 8) q check41 (by decide +kernel)))).append
          ((project (u:=366) (Blocks.order 8) q check42 (by decide +kernel)).append
            ((project (u:=193) (Blocks.order 8) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater47

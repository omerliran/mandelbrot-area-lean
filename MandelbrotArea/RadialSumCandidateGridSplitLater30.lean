module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater30

/-!
# Individual orders in the later range, group 30
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater30
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1157213426117553742305171515459850004891169502247678699630794125338912714189148014129101178993842)
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900) 1452024 := by
  have q := later_sound
  exact (((((project (u:=9944) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=368025) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=10726) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=587) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=19530) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=1513) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=4916) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=938) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=2381) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=298683) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=8047) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=5455) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=5171) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=6821) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=6093) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=757) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=4965) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=4746) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=3004) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=5867) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=4757) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=12732) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=3349) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=127463) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=4271) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=2239) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=2268) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=9765) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=3227) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=10658) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=32667) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=8089) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=22579) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=3098) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=1467) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=369808) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=2116) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=24644) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=924) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=5217) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=1018) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=7307) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=11692) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=3762) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=8738) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1157213426117553742305171515459850004891169502247678699630794125338912714189148014129101178993842)
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900) 321340 := by
  have q := later_sound
  exact (((((project (u:=2233) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=532) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=245) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2439) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=785) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1392) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=29188) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=15748) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=844) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=351) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=27261) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=440) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=20384) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=848) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=30011) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=609) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=905) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=1164) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=17504) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=752) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=1335) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=24296) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=170) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=12528) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=671) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=28085) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=404) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=890) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1145) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1383) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=4693) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=2587) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=4717) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=368) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=3005) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=608) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=27850) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=185) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=22869) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=23733) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=1715) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=1008) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=1240) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=1580) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=640) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1157213426117553742305171515459850004891169502247678699630794125338912714189148014129101178993842)
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900) 68564 := by
  have q := later_sound
  exact (((((project (u:=2042) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=895) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=2898) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1477) (Blocks.order 5) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check4))))).append
        (((skip_packet (Blocks.order 5) (selected q check5)).append
            ((project (u:=3921) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=3502) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check8)).append
            ((project (u:=3242) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=1069) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 5) (selected q check11)).append
            (skip_packet (Blocks.order 5) (selected q check12))).append
          ((project (u:=5469) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=1405) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=1612) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=1675) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=44) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=47) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=2683) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=1180) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=1389) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=2228) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=1404) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=455) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=2012) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=3294) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check27)).append
            ((skip_packet (Blocks.order 5) (selected q check28)).append
              (skip_packet (Blocks.order 5) (selected q check29)))).append
          ((project (u:=2370) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=418) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=816) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=218) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=304) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=3161) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=3470) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=131) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=1179) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=1794) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=1408) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=7046) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=452) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=1842) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=12) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1157213426117553742305171515459850004891169502247678699630794125338912714189148014129101178993842)
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900) 13673 := by
  have q := later_sound
  exact (((((project (u:=349) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=212) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=324) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=249) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=115) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=645) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=245) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=448) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=563) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=167) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=128) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=360) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=567) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=188) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=387) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=206) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=294) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=125) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=360) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=1041) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=142) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=623) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=54) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=103) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=208) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=261) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=220) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=94) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((skip_packet (Blocks.order 6) (selected q check30)).append
            ((project (u:=141) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=121) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=115) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=305) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=357) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=406) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=396) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=231) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((project (u:=340) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=188) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=2064) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=157) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=174) (Blocks.order 6) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1157213426117553742305171515459850004891169502247678699630794125338912714189148014129101178993842)
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900) 339 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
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
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=60) (Blocks.order 7) q check20 (by decide +kernel)).append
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
        (((project (u:=53) (Blocks.order 7) q check39 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (project (u:=226) (Blocks.order 7) q check41 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((skip_packet (Blocks.order 7) (selected q check43)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1157213426117553742305171515459850004891169502247678699630794125338912714189148014129101178993842)
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900) 261 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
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
        (((skip_packet (Blocks.order 8) (selected q check16)).append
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
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((project (u:=261) (Blocks.order 8) q check28 (by decide +kernel)).append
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
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater30

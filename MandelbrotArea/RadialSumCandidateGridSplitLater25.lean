module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater25

/-!
# Individual orders in the later range, group 25
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater25
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346)
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267) 1278284 := by
  have q := later_sound
  exact (((((project (u:=8136) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=15853) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=7356) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=5045) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=3578) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=21534) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=19808) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=34928) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=2226) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=10288) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=8819) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=2917) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=19168) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=48612) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=6501) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=2341) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=2688) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=51489) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=4285) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=3687) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=48674) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=11574) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=4583) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=715795) (Blocks.order 3) q check23 (by decide +kernel)).append
              (project (u:=2470) (Blocks.order 3) q check24 (by decide +kernel))))).append
        (((project (u:=7440) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=3689) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=520) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=8923) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=7727) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=1905) (Blocks.order 3) q check30 (by decide +kernel)).append
            (project (u:=1147) (Blocks.order 3) q check31 (by decide +kernel))).append
          ((project (u:=34601) (Blocks.order 3) q check32 (by decide +kernel)).append
            ((project (u:=2578) (Blocks.order 3) q check33 (by decide +kernel)).append
              (project (u:=60598) (Blocks.order 3) q check34 (by decide +kernel))))).append
        (((project (u:=4834) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=55317) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=9255) (Blocks.order 3) q check37 (by decide +kernel)))).append
          ((project (u:=8711) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=3880) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=4804) (Blocks.order 3) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346)
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267) 211834 := by
  have q := later_sound
  exact (((((project (u:=3732) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=787) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=5284) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=331) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2666) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1542) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=2057) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=8912) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=4810) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=4643) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=572) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=3594) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=2021) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=6824) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=581) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=803) (Blocks.order 4) q check15 (by decide +kernel)).append
            (project (u:=2962) (Blocks.order 4) q check16 (by decide +kernel))).append
          ((project (u:=2998) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=3496) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=3546) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=45149) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=3457) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=234) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=2637) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=777) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=1231) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=6251) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=29962) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1657) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=800) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=2572) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=30549) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=276) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=1869) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=6349) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=1940) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=4334) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=3483) (Blocks.order 4) q check37 (by decide +kernel)))).append
          ((project (u:=893) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=4338) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=915) (Blocks.order 4) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346)
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267) 57558 := by
  have q := later_sound
  exact (((((project (u:=430) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=268) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=527) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=183) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=255) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=2180) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=359) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=1079) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=2950) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=550) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=2415) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=1924) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=333) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=642) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=136) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=551) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=368) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=287) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=295) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=1004) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=2437) (Blocks.order 5) q check20 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check21))).append
          ((project (u:=2863) (Blocks.order 5) q check22 (by decide +kernel)).append
            ((project (u:=309) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=2872) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=2459) (Blocks.order 5) q check25 (by decide +kernel)).append
            (project (u:=496) (Blocks.order 5) q check26 (by decide +kernel))).append
          ((project (u:=4230) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=684) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=319) (Blocks.order 5) q check29 (by decide +kernel)))))).append
      ((((project (u:=1793) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=1983) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=325) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((project (u:=1912) (Blocks.order 5) q check33 (by decide +kernel)).append
              (project (u:=553) (Blocks.order 5) q check34 (by decide +kernel))))).append
        (((project (u:=997) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=537) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=223) (Blocks.order 5) q check37 (by decide +kernel)))).append
          ((project (u:=15181) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=459) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=190) (Blocks.order 5) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346)
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267) 81442 := by
  have q := later_sound
  exact (((((project (u:=736) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=106) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=197) (Blocks.order 6) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((skip_packet (Blocks.order 6) (selected q check7)).append
            ((project (u:=427) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=342) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=114) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=108) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check12)).append
            ((skip_packet (Blocks.order 6) (selected q check13)).append
              (skip_packet (Blocks.order 6) (selected q check14))))).append
        (((project (u:=1099) (Blocks.order 6) q check15 (by decide +kernel)).append
            (project (u:=73092) (Blocks.order 6) q check16 (by decide +kernel))).append
          ((project (u:=36) (Blocks.order 6) q check17 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check18)).append
              (skip_packet (Blocks.order 6) (selected q check19))))))).append
    (((((project (u:=257) (Blocks.order 6) q check20 (by decide +kernel)).append
            (project (u:=368) (Blocks.order 6) q check21 (by decide +kernel))).append
          ((project (u:=353) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=148) (Blocks.order 6) q check23 (by decide +kernel)).append
              (project (u:=502) (Blocks.order 6) q check24 (by decide +kernel))))).append
        (((project (u:=153) (Blocks.order 6) q check25 (by decide +kernel)).append
            (project (u:=319) (Blocks.order 6) q check26 (by decide +kernel))).append
          ((project (u:=465) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=120) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=185) (Blocks.order 6) q check29 (by decide +kernel)))))).append
      ((((project (u:=78) (Blocks.order 6) q check30 (by decide +kernel)).append
            (project (u:=382) (Blocks.order 6) q check31 (by decide +kernel))).append
          ((project (u:=158) (Blocks.order 6) q check32 (by decide +kernel)).append
            ((project (u:=174) (Blocks.order 6) q check33 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check34))))).append
        (((skip_packet (Blocks.order 6) (selected q check35)).append
            ((skip_packet (Blocks.order 6) (selected q check36)).append
              (skip_packet (Blocks.order 6) (selected q check37)))).append
          ((project (u:=1476) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check39)).append
              (project (u:=47) (Blocks.order 6) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346)
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267) 6406 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=24) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((project (u:=6221) (Blocks.order 7) q check15 (by decide +kernel)).append
            (project (u:=161) (Blocks.order 7) q check16 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check17)).append
            ((skip_packet (Blocks.order 7) (selected q check18)).append
              (skip_packet (Blocks.order 7) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check20)).append
            (skip_packet (Blocks.order 7) (selected q check21))).append
          ((skip_packet (Blocks.order 7) (selected q check22)).append
            ((skip_packet (Blocks.order 7) (selected q check23)).append
              (skip_packet (Blocks.order 7) (selected q check24))))).append
        (((skip_packet (Blocks.order 7) (selected q check25)).append
            (skip_packet (Blocks.order 7) (selected q check26))).append
          ((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check30)).append
            (skip_packet (Blocks.order 7) (selected q check31))).append
          ((skip_packet (Blocks.order 7) (selected q check32)).append
            ((skip_packet (Blocks.order 7) (selected q check33)).append
              (skip_packet (Blocks.order 7) (selected q check34))))).append
        (((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37)))).append
          ((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346)
      (-1428952225651446050867405583519935574245651166784997636025982491438007175472465382696846027583267) 1488 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((project (u:=274) (Blocks.order 8) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((project (u:=612) (Blocks.order 8) q check15 (by decide +kernel)).append
            (project (u:=310) (Blocks.order 8) q check16 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check17)).append
            ((skip_packet (Blocks.order 8) (selected q check18)).append
              (skip_packet (Blocks.order 8) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check20)).append
            (skip_packet (Blocks.order 8) (selected q check21))).append
          ((skip_packet (Blocks.order 8) (selected q check22)).append
            ((skip_packet (Blocks.order 8) (selected q check23)).append
              (skip_packet (Blocks.order 8) (selected q check24))))).append
        (((skip_packet (Blocks.order 8) (selected q check25)).append
            (skip_packet (Blocks.order 8) (selected q check26))).append
          ((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check30)).append
            (skip_packet (Blocks.order 8) (selected q check31))).append
          ((skip_packet (Blocks.order 8) (selected q check32)).append
            ((skip_packet (Blocks.order 8) (selected q check33)).append
              (skip_packet (Blocks.order 8) (selected q check34))))).append
        (((project (u:=292) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37)))).append
          ((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater25

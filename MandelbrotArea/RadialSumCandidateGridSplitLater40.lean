module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater40

/-!
# Individual orders in the later range, group 40
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater40
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720)
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905) 2578486 := by
  have q := later_sound
  exact (((((project (u:=2007) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=12547) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=907) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=7043) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=4660) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=18645) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=52435) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=5750) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=1603) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=47859) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=23175) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=5850) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=2476) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=45676) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=41079) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=6454) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=9400) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=3852) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=3252) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=13419) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=10535) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=3678) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=86810) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=8964) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=5329) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=10390) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=19653) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=4414) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=50552) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=2166) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=2905) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=2911) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=31036) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=2801) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=3676) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=7914) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=9111) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=38687) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=1098) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=2966) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=7253) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=60933) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=2931) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=1893684) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720)
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905) 561753 := by
  have q := later_sound
  exact (((((project (u:=1061) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1078) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=859) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=758) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1595) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=7892) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=1582) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=3255) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=5117) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=265) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=4469) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=9404) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=3620) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=3167) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=153539) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=822) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1243) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=6104) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1345) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=2214) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=1163) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=4076) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=9529) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=3360) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=683) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=1183) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=4469) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=569) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=3945) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=3740) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=2851) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=170205) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=2122) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=20733) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=1016) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=1016) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=610) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=3557) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=107353) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=506) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=1014) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=6853) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=1329) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=482) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720)
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905) 177486 := by
  have q := later_sound
  exact (((((project (u:=17) (Blocks.order 5) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check1))).append
          ((project (u:=111) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=10578) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=265) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=707) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=10680) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=601) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=908) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=14982) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=905) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=954) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=384) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=9890) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=18502) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=298) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=14994) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=673) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=488) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=362) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check20)).append
              (project (u:=966) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=588) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=10421) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=14506) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check25)).append
              (project (u:=3811) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=483) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=3496) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=416) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=15416) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=7409) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=499) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=1407) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=278) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=9527) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check36)).append
              (project (u:=431) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=5523) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=257) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=443) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=622) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=6255) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=8433) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720)
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905) 30168 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=707) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=856) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=474) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=1949) (Blocks.order 6) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((project (u:=1572) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=19) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=15) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=1054) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=2893) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=1798) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check14)).append
              (project (u:=425) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=776) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=1628) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=1005) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check19)).append
            ((project (u:=1075) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=722) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=1033) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=1043) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=504) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=98) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=948) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=1595) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=976) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=1834) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=356) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=579) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=177) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=59) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=573) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=637) (Blocks.order 6) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check37))))).append
        (((project (u:=1018) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check39)).append
              (project (u:=999) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check41)).append
            ((project (u:=318) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=453) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720)
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905) 6767 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=91) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=160) (Blocks.order 7) q check6 (by decide +kernel)).append
              (project (u:=251) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((project (u:=201) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=116) (Blocks.order 7) q check9 (by decide +kernel)).append
              (project (u:=72) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((project (u:=79) (Blocks.order 7) q check11 (by decide +kernel)).append
            (project (u:=239) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=143) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((project (u:=205) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=61) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((project (u:=280) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((project (u:=182) (Blocks.order 7) q check17 (by decide +kernel)).append
              (project (u:=152) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=155) (Blocks.order 7) q check20 (by decide +kernel)).append
              (project (u:=39) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((project (u:=190) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=161) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=202) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=44) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=72) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((project (u:=59) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=110) (Blocks.order 7) q check28 (by decide +kernel)).append
              (project (u:=118) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((project (u:=138) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=168) (Blocks.order 7) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((project (u:=55) (Blocks.order 7) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((project (u:=3024) (Blocks.order 7) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720)
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905) 437 := by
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
            ((project (u:=231) (Blocks.order 8) q check17 (by decide +kernel)).append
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
        (((project (u:=206) (Blocks.order 8) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater40

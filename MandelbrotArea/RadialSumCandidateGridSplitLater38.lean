module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater38

/-!
# Individual orders in the later range, group 38
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater38
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537)
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670) 1018559 := by
  have q := later_sound
  exact (((((project (u:=22644) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=60158) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=11285) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=3010) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=29190) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=28026) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=5630) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=7272) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=4872) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=1419) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=4549) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=1794) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=10717) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=7350) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=6453) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=4150) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=39539) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=8464) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=460220) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=29695) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=7570) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=1450) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=4086) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=2019) (Blocks.order 3) q check23 (by decide +kernel)).append
              (project (u:=6718) (Blocks.order 3) q check24 (by decide +kernel))))).append
        (((project (u:=1583) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=31982) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=1208) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=38949) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=31603) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=6280) (Blocks.order 3) q check30 (by decide +kernel)).append
            (project (u:=43121) (Blocks.order 3) q check31 (by decide +kernel))).append
          ((project (u:=2529) (Blocks.order 3) q check32 (by decide +kernel)).append
            ((project (u:=9194) (Blocks.order 3) q check33 (by decide +kernel)).append
              (project (u:=2306) (Blocks.order 3) q check34 (by decide +kernel))))).append
        (((project (u:=23691) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=2509) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=25871) (Blocks.order 3) q check37 (by decide +kernel)))).append
          ((project (u:=22549) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=3281) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=3623) (Blocks.order 3) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537)
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670) 536020 := by
  have q := later_sound
  exact (((((project (u:=2743) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=5988) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=865) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1897) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3957) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2172) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=2382) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=2738) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=27198) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=478) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=838) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=4860) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=2613) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=591) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=1412) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=3868) (Blocks.order 4) q check15 (by decide +kernel)).append
            (project (u:=372) (Blocks.order 4) q check16 (by decide +kernel))).append
          ((project (u:=2973) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=5323) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=28733) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=1032) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=1744) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=867) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=183) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=3964) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=1185) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=203884) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=6238) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=3094) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=4117) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=2625) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=3719) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=2088) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=821) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=2103) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=1209) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=5894) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=177190) (Blocks.order 4) q check37 (by decide +kernel)))).append
          ((project (u:=4939) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=6716) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=407) (Blocks.order 4) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537)
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670) 100813 := by
  have q := later_sound
  exact (((((project (u:=401) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=562) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=190) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=8299) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=10934) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=617) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=312) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=1642) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=115) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=258) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=227) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=381) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=142) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=14327) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=1583) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=307) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=2140) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=305) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=403) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=1486) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=170) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=1817) (Blocks.order 5) q check21 (by decide +kernel))).append
          ((project (u:=11789) (Blocks.order 5) q check22 (by decide +kernel)).append
            ((project (u:=2744) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=16309) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=166) (Blocks.order 5) q check25 (by decide +kernel)).append
            (project (u:=329) (Blocks.order 5) q check26 (by decide +kernel))).append
          ((project (u:=1698) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=585) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=764) (Blocks.order 5) q check29 (by decide +kernel)))))).append
      ((((project (u:=469) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=685) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=805) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check33)).append
              (project (u:=406) (Blocks.order 5) q check34 (by decide +kernel))))).append
        (((project (u:=221) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=14839) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=788) (Blocks.order 5) q check37 (by decide +kernel)))).append
          ((project (u:=571) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=973) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=54) (Blocks.order 5) q check40 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537)
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670) 16607 := by
  have q := later_sound
  exact (((((project (u:=814) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=446) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=581) (Blocks.order 6) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((project (u:=613) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=127) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=694) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=883) (Blocks.order 6) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((project (u:=277) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=1124) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=72) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=869) (Blocks.order 6) q check15 (by decide +kernel)).append
            (project (u:=104) (Blocks.order 6) q check16 (by decide +kernel))).append
          ((project (u:=331) (Blocks.order 6) q check17 (by decide +kernel)).append
            ((project (u:=103) (Blocks.order 6) q check18 (by decide +kernel)).append
              (project (u:=834) (Blocks.order 6) q check19 (by decide +kernel))))))).append
    (((((project (u:=223) (Blocks.order 6) q check20 (by decide +kernel)).append
            (project (u:=198) (Blocks.order 6) q check21 (by decide +kernel))).append
          ((project (u:=1102) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=1147) (Blocks.order 6) q check23 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check24))))).append
        (((project (u:=179) (Blocks.order 6) q check25 (by decide +kernel)).append
            (project (u:=789) (Blocks.order 6) q check26 (by decide +kernel))).append
          ((project (u:=661) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check28)).append
              (project (u:=23) (Blocks.order 6) q check29 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check30)).append
            (project (u:=748) (Blocks.order 6) q check31 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check32)).append
            ((project (u:=735) (Blocks.order 6) q check33 (by decide +kernel)).append
              (project (u:=778) (Blocks.order 6) q check34 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check35)).append
            ((project (u:=1574) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=545) (Blocks.order 6) q check37 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check38)).append
            ((project (u:=33) (Blocks.order 6) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check40)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537)
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670) 69 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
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
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            (skip_packet (Blocks.order 7) (selected q check16))).append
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
            ((project (u:=69) (Blocks.order 7) q check33 (by decide +kernel)).append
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
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537)
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670) 0 := by
  exact skip_packet (Blocks.order 8) proof


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater38

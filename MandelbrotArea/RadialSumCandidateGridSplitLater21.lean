module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater21

/-!
# Individual orders in the later range, group 21
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater21
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084)
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443) 3974748 := by
  have q := later_sound
  exact (((((project (u:=586) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=1660) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=703) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=1114) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1936) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 3) (selected q check5)).append
            (skip_packet (Blocks.order 3) (selected q check6))).append
          ((project (u:=2496) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) (selected q check8)).append
              (project (u:=2344) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 3) (selected q check10)).append
            (project (u:=15524) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=5991) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=17201) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=22921) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=48298) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=4945) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=2534) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=156753) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=1881) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=35621) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=5989) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=18384) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=8261) (Blocks.order 3) q check23 (by decide +kernel)).append
              (project (u:=1964) (Blocks.order 3) q check24 (by decide +kernel))))).append
        (((project (u:=12093) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=2332) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=13104) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=6685) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=387185) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=2714) (Blocks.order 3) q check30 (by decide +kernel)).append
            (project (u:=6611) (Blocks.order 3) q check31 (by decide +kernel))).append
          ((project (u:=24041) (Blocks.order 3) q check32 (by decide +kernel)).append
            ((project (u:=1869) (Blocks.order 3) q check33 (by decide +kernel)).append
              (project (u:=19901) (Blocks.order 3) q check34 (by decide +kernel))))).append
        (((project (u:=4462) (Blocks.order 3) q check35 (by decide +kernel)).append
            (project (u:=17033) (Blocks.order 3) q check36 (by decide +kernel))).append
          ((project (u:=31017) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=4031) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=3084564) (Blocks.order 3) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084)
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443) 391508 := by
  have q := later_sound
  exact (((((project (u:=19831) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=13033) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=3912) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=5988) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1111) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=4668) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=8265) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=164434) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=2814) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=491) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=379) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=1530) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=6609) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=2213) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=4686) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=2581) (Blocks.order 4) q check15 (by decide +kernel)).append
            (project (u:=2334) (Blocks.order 4) q check16 (by decide +kernel))).append
          ((project (u:=3580) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=13184) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=5185) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=2537) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=2193) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=3603) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=836) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=31802) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=1763) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=21709) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=2100) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1130) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=935) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=21151) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=1021) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=3387) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=8478) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=4018) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=2128) (Blocks.order 4) q check35 (by decide +kernel)).append
            (project (u:=6847) (Blocks.order 4) q check36 (by decide +kernel))).append
          ((project (u:=3370) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=578) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=5094) (Blocks.order 4) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084)
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443) 1000815 := by
  have q := later_sound
  exact (((((project (u:=3389) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=956) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=89) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=2730) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1838) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1265) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=470) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=905407) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=3052) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=10310) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=11569) (Blocks.order 5) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check11))).append
          ((project (u:=1631) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check13)).append
              (project (u:=2194) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=858) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=449) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=990) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=1548) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=863) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=527) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=15721) (Blocks.order 5) q check21 (by decide +kernel))).append
          ((project (u:=464) (Blocks.order 5) q check22 (by decide +kernel)).append
            ((project (u:=1773) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=1709) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=1892) (Blocks.order 5) q check25 (by decide +kernel)).append
            (project (u:=3318) (Blocks.order 5) q check26 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check27)).append
            ((project (u:=3002) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=1318) (Blocks.order 5) q check29 (by decide +kernel)))))).append
      ((((project (u:=945) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=19) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=553) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((project (u:=855) (Blocks.order 5) q check33 (by decide +kernel)).append
              (project (u:=2153) (Blocks.order 5) q check34 (by decide +kernel))))).append
        (((project (u:=127) (Blocks.order 5) q check35 (by decide +kernel)).append
            (project (u:=882) (Blocks.order 5) q check36 (by decide +kernel))).append
          ((project (u:=256) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=15546) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=147) (Blocks.order 5) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084)
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443) 187743 := by
  have q := later_sound
  exact (((((project (u:=1326) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=174) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=45415) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=917) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=113) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=711) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=866) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=850) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=1401) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=542) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=49707) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=629) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=139) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=1152) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=143) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            (skip_packet (Blocks.order 6) (selected q check16))).append
          ((skip_packet (Blocks.order 6) (selected q check17)).append
            ((skip_packet (Blocks.order 6) (selected q check18)).append
              (project (u:=123) (Blocks.order 6) q check19 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check20)).append
            (project (u:=1486) (Blocks.order 6) q check21 (by decide +kernel))).append
          ((project (u:=55) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=210) (Blocks.order 6) q check23 (by decide +kernel)).append
              (project (u:=551) (Blocks.order 6) q check24 (by decide +kernel))))).append
        (((project (u:=303) (Blocks.order 6) q check25 (by decide +kernel)).append
            (project (u:=338) (Blocks.order 6) q check26 (by decide +kernel))).append
          ((project (u:=309) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=382) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=275) (Blocks.order 6) q check29 (by decide +kernel)))))).append
      ((((project (u:=75974) (Blocks.order 6) q check30 (by decide +kernel)).append
            (project (u:=983) (Blocks.order 6) q check31 (by decide +kernel))).append
          ((project (u:=42) (Blocks.order 6) q check32 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check33)).append
              (project (u:=187) (Blocks.order 6) q check34 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check35)).append
            (project (u:=827) (Blocks.order 6) q check36 (by decide +kernel))).append
          ((project (u:=57) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=1436) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=120) (Blocks.order 6) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084)
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443) 26195 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=2286) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=3657) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (project (u:=3505) (Blocks.order 7) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (project (u:=3026) (Blocks.order 7) q check9 (by decide +kernel)))))).append
      ((((project (u:=137) (Blocks.order 7) q check10 (by decide +kernel)).append
            (project (u:=2222) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((project (u:=49) (Blocks.order 7) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            (project (u:=4420) (Blocks.order 7) q check16 (by decide +kernel))).append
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
      ((((project (u:=273) (Blocks.order 7) q check30 (by decide +kernel)).append
            (project (u:=6620) (Blocks.order 7) q check31 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check32)).append
            ((skip_packet (Blocks.order 7) (selected q check33)).append
              (skip_packet (Blocks.order 7) (selected q check34))))).append
        (((skip_packet (Blocks.order 7) (selected q check35)).append
            (skip_packet (Blocks.order 7) (selected q check36))).append
          ((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (skip_packet (Blocks.order 7) (selected q check39)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1749449851190337165071281061806581409036248002513785528125933132209982587035034757360286479920084)
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443) 5411 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=422) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=320) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((project (u:=231) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=425) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (project (u:=450) (Blocks.order 8) q check6 (by decide +kernel))).append
          ((project (u:=266) (Blocks.order 8) q check7 (by decide +kernel)).append
            ((project (u:=259) (Blocks.order 8) q check8 (by decide +kernel)).append
              (project (u:=166) (Blocks.order 8) q check9 (by decide +kernel)))))).append
      ((((project (u:=407) (Blocks.order 8) q check10 (by decide +kernel)).append
            (project (u:=552) (Blocks.order 8) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            (project (u:=365) (Blocks.order 8) q check16 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check17)).append
            ((skip_packet (Blocks.order 8) (selected q check18)).append
              (skip_packet (Blocks.order 8) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check20)).append
            (skip_packet (Blocks.order 8) (selected q check21))).append
          ((skip_packet (Blocks.order 8) (selected q check22)).append
            ((project (u:=299) (Blocks.order 8) q check23 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check24))))).append
        (((skip_packet (Blocks.order 8) (selected q check25)).append
            (skip_packet (Blocks.order 8) (selected q check26))).append
          ((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))))).append
      ((((project (u:=301) (Blocks.order 8) q check30 (by decide +kernel)).append
            (project (u:=651) (Blocks.order 8) q check31 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check32)).append
            ((skip_packet (Blocks.order 8) (selected q check33)).append
              (skip_packet (Blocks.order 8) (selected q check34))))).append
        (((project (u:=297) (Blocks.order 8) q check35 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check36))).append
          ((skip_packet (Blocks.order 8) (selected q check37)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (skip_packet (Blocks.order 8) (selected q check39)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater21

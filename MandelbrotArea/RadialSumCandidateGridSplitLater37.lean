module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater37

/-!
# Individual orders in the later range, group 37
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater37
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493)
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537) 2637513 := by
  have q := later_sound
  exact (((((project (u:=1111) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3774) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=2309) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=3038) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=4097) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=124525) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=2363) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=4449) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=2268) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=2600) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=83312) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=10641) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=5683) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=7151) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=3111) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=12450) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=6075) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=8574) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=96828) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=1882) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=6676) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=29907) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=27649) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=2019819) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=7506) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=3871) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=5291) (Blocks.order 3) q check26 (by decide +kernel)).append
            (project (u:=7286) (Blocks.order 3) q check27 (by decide +kernel))).append
          ((project (u:=5200) (Blocks.order 3) q check28 (by decide +kernel)).append
            ((project (u:=3405) (Blocks.order 3) q check29 (by decide +kernel)).append
              (project (u:=29413) (Blocks.order 3) q check30 (by decide +kernel)))))).append
      ((((project (u:=19406) (Blocks.order 3) q check31 (by decide +kernel)).append
            (project (u:=19345) (Blocks.order 3) q check32 (by decide +kernel))).append
          ((project (u:=9626) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=6402) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=2712) (Blocks.order 3) q check35 (by decide +kernel))))).append
        (((project (u:=160) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=3870) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=15495) (Blocks.order 3) q check38 (by decide +kernel)))).append
          ((project (u:=7413) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=12199) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=8621) (Blocks.order 3) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493)
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537) 719097 := by
  have q := later_sound
  exact (((((project (u:=9431) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1505) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=13949) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=664) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=527) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=6410) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=7272) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=696) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=12244) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=566) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=4210) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=1435) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=3386) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=824) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=198119) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=4158) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=1935) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=1217) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=8424) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=105444) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=645) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=5676) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=2662) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=1046) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=2499) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=2007) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=1861) (Blocks.order 4) q check26 (by decide +kernel)).append
            (project (u:=3412) (Blocks.order 4) q check27 (by decide +kernel))).append
          ((project (u:=5340) (Blocks.order 4) q check28 (by decide +kernel)).append
            ((project (u:=2631) (Blocks.order 4) q check29 (by decide +kernel)).append
              (project (u:=2936) (Blocks.order 4) q check30 (by decide +kernel)))))).append
      ((((project (u:=3797) (Blocks.order 4) q check31 (by decide +kernel)).append
            (project (u:=3088) (Blocks.order 4) q check32 (by decide +kernel))).append
          ((project (u:=2039) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=782) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=5113) (Blocks.order 4) q check35 (by decide +kernel))))).append
        (((project (u:=279111) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=4050) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=1317) (Blocks.order 4) q check38 (by decide +kernel)))).append
          ((project (u:=3253) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=2707) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=709) (Blocks.order 4) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493)
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537) 103734 := by
  have q := later_sound
  exact (((((project (u:=725) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=582) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1402) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1581) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=448) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1032) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=991) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=1827) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=814) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=796) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=806) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=1674) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=1703) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=1636) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=20222) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=677) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=134) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=394) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=5601) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=688) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=172) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=935) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=287) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=8122) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=7345) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=191) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=951) (Blocks.order 5) q check26 (by decide +kernel)).append
            (project (u:=306) (Blocks.order 5) q check27 (by decide +kernel))).append
          ((project (u:=679) (Blocks.order 5) q check28 (by decide +kernel)).append
            ((project (u:=11428) (Blocks.order 5) q check29 (by decide +kernel)).append
              (project (u:=9435) (Blocks.order 5) q check30 (by decide +kernel)))))).append
      ((((project (u:=651) (Blocks.order 5) q check31 (by decide +kernel)).append
            (project (u:=1201) (Blocks.order 5) q check32 (by decide +kernel))).append
          ((project (u:=325) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=166) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=455) (Blocks.order 5) q check35 (by decide +kernel))))).append
        (((project (u:=15413) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=444) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=246) (Blocks.order 5) q check38 (by decide +kernel)))).append
          ((project (u:=513) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=536) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=200) (Blocks.order 5) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493)
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537) 15060 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=21) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=19) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((project (u:=123) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check8)).append
              (skip_packet (Blocks.order 6) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check10)).append
            (project (u:=162) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=67) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=289) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=2119) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=629) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check16)).append
              (skip_packet (Blocks.order 6) (selected q check17)))).append
          ((project (u:=217) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((project (u:=748) (Blocks.order 6) q check19 (by decide +kernel)).append
              (project (u:=84) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=1093) (Blocks.order 6) q check21 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check22))).append
          ((project (u:=435) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=390) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=1012) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check26)).append
            (project (u:=676) (Blocks.order 6) q check27 (by decide +kernel))).append
          ((project (u:=602) (Blocks.order 6) q check28 (by decide +kernel)).append
            ((project (u:=827) (Blocks.order 6) q check29 (by decide +kernel)).append
              (project (u:=652) (Blocks.order 6) q check30 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check31)).append
            (project (u:=836) (Blocks.order 6) q check32 (by decide +kernel))).append
          ((project (u:=554) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check34)).append
              (project (u:=1275) (Blocks.order 6) q check35 (by decide +kernel))))).append
        (((project (u:=766) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=843) (Blocks.order 6) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check38)))).append
          ((project (u:=35) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check40)).append
              (project (u:=586) (Blocks.order 6) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493)
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537) 4219 := by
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
              (project (u:=205) (Blocks.order 7) q check14 (by decide +kernel))))).append
        (((project (u:=127) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (skip_packet (Blocks.order 7) (selected q check17)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            (skip_packet (Blocks.order 7) (selected q check27))).append
          ((skip_packet (Blocks.order 7) (selected q check28)).append
            ((skip_packet (Blocks.order 7) (selected q check29)).append
              (skip_packet (Blocks.order 7) (selected q check30)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check31)).append
            (skip_packet (Blocks.order 7) (selected q check32))).append
          ((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35))))).append
        (((project (u:=3887) (Blocks.order 7) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (skip_packet (Blocks.order 7) (selected q check38)))).append
          ((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-560052184583009392791313090931642296200986875649205920134948301485267431509324349777519195803493)
      (-476576128581098837300757155861810436680830605182540930436427174175843467249289075855931735146537) 612 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((project (u:=232) (Blocks.order 8) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17)))).append
          ((skip_packet (Blocks.order 8) (selected q check18)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (skip_packet (Blocks.order 8) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((skip_packet (Blocks.order 8) (selected q check24)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            (skip_packet (Blocks.order 8) (selected q check27))).append
          ((skip_packet (Blocks.order 8) (selected q check28)).append
            ((skip_packet (Blocks.order 8) (selected q check29)).append
              (skip_packet (Blocks.order 8) (selected q check30)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check31)).append
            (skip_packet (Blocks.order 8) (selected q check32))).append
          ((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35))))).append
        (((project (u:=380) (Blocks.order 8) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38)))).append
          ((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater37

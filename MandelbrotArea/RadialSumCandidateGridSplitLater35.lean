module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater35

/-!
# Individual orders in the later range, group 35
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater35
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744)
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218) 3942581 := by
  have q := later_sound
  exact (((((project (u:=5996) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=49211) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=3397) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=121147) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=3731) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=3945) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=5384) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=1959) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=431929) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=1634) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=7775) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=13618) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=3451) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=20201) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=1746) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=7056) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=3816) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=1032) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=10548) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=6868) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=1341) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=39335) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=2810430) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=6461) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=17099) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=15599) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=2483) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=4969) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=3354) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=32310) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=31053) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=107581) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=4731) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=20259) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=7573) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=8572) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=1754) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=1190) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=92963) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=4574) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=4817) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=10344) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=5624) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=1214) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=2507) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744)
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218) 331708 := by
  have q := later_sound
  exact (((((project (u:=451) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=3884) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=2573) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=9957) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=964) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=943) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=659) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1773) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=611) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=30110) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=3282) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1450) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=330) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=2196) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=8036) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=903) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1749) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=3269) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=2279) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=931) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=2255) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=6801) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=847) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=2209) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1337) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=948) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=27383) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=21319) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=152617) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=433) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=2274) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=2617) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=4690) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=8447) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=1810) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=1026) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=1679) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=360) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=122) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=304) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=6035) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=1279) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=1024) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=748) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=6794) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744)
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218) 104585 := by
  have q := later_sound
  exact (((((project (u:=2208) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=382) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1422) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=540) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=958) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=15221) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=313) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=1783) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check8)).append
            ((project (u:=2032) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=2015) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=141) (Blocks.order 5) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check12))).append
          ((project (u:=259) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=1041) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=2091) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=209) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=1500) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=13161) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check19)).append
            ((project (u:=852) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=590) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=92) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=9809) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=480) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=65) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=8808) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=2260) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=1207) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=750) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=751) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=7554) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=1007) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=499) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=206) (Blocks.order 5) q check34 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check35)))).append
          ((project (u:=245) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=2453) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=894) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=18603) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=30) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=1445) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=438) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=271) (Blocks.order 5) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744)
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218) 139506 := by
  have q := later_sound
  exact (((((project (u:=186) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=78) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=751) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=1270) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=82) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=86) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=813) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=269) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=202) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=1188) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=69196) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=81) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check14)).append
              (project (u:=758) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=798) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=76) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=711) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=103) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (project (u:=98) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=1430) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=36) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=554) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=95) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=554) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=1627) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=154) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=655) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=535) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=341) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=112) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=59) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=48672) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=747) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=239) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=135) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=1003) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((project (u:=164) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=3657) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=145) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=616) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check43)).append
              (project (u:=1230) (Blocks.order 6) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744)
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218) 28606 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (project (u:=3173) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=4917) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=131) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=124) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=54) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=5371) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (project (u:=58) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=120) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((project (u:=3083) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((project (u:=58) (Blocks.order 7) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((project (u:=63) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=4273) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((project (u:=79) (Blocks.order 7) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((project (u:=53) (Blocks.order 7) q check33 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (project (u:=2661) (Blocks.order 7) q check35 (by decide +kernel)))).append
          ((project (u:=35) (Blocks.order 7) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (project (u:=164) (Blocks.order 7) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((project (u:=298) (Blocks.order 7) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((project (u:=3891) (Blocks.order 7) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744)
      (-734961939269423970729862540285542242735149676821322912965915530093366624699746093416056907601218) 5062 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=187) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=437) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=200) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (project (u:=284) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((project (u:=270) (Blocks.order 8) q check11 (by decide +kernel)).append
            (project (u:=534) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((project (u:=198) (Blocks.order 8) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((project (u:=260) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((project (u:=182) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (project (u:=343) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=241) (Blocks.order 8) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((project (u:=269) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((project (u:=139) (Blocks.order 8) q check34 (by decide +kernel)).append
              (project (u:=234) (Blocks.order 8) q check35 (by decide +kernel)))).append
          ((project (u:=139) (Blocks.order 8) q check36 (by decide +kernel)).append
            ((project (u:=241) (Blocks.order 8) q check37 (by decide +kernel)).append
              (project (u:=254) (Blocks.order 8) q check38 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((project (u:=171) (Blocks.order 8) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((project (u:=479) (Blocks.order 8) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater35

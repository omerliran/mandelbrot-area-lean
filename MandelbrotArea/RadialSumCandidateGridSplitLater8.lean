module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater8

/-!
# Individual orders in the later range, group 8
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater8
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620)
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247) 4727284 := by
  have q := later_sound
  exact (((((project (u:=4664) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=2165) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=16907) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=5308) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=8108) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=7153) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=7118) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=2490) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=6908) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=4484) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=4440) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=14553) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=1122) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=50064) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=740) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=5484) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=2528) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=9140) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=7956) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=6339) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=3639942) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=2332) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=9688) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=813) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=385527) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=6634) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=2142) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=2259) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=12594) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=8098) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=5483) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=462) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=34661) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=2399) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=6377) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=11177) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=3915) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=4077) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=5300) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=8870) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=11701) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=387400) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=1636) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=5398) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=728) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620)
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247) 581620 := by
  have q := later_sound
  exact (((((project (u:=766) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=30804) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=25735) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2097) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1129) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1573) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=784) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=6216) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=29171) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=1536) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=310360) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=3333) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=119) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=1149) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=699) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1963) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=24942) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=845) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=602) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=1115) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=4941) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=781) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=648) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=20981) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=3149) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=321) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=674) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=790) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1622) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1770) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=915) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=38209) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=3638) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1399) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=579) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=2664) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=24746) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=500) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=223) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=1982) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=3716) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=673) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=20998) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=763) (Blocks.order 4) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620)
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247) 93693 := by
  have q := later_sound
  exact (((((project (u:=2626) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1353) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1471) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=190) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=190) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1799) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=19314) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=2243) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check8)).append
            ((project (u:=2256) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=2065) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=375) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=220) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=142) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=217) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=122) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=15390) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=1979) (Blocks.order 5) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check18)))).append
          ((project (u:=1803) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=556) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=139) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1778) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=14180) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=114) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=264) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=3086) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=180) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=47) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=68) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=3777) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=3115) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=616) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=416) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=97) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=172) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=1318) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=1875) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=21) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=61) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=1780) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=2214) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=1130) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=1074) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=1860) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620)
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247) 90279 := by
  have q := later_sound
  exact (((((project (u:=377) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=405) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=298) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=198) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=255) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=1017) (Blocks.order 6) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((project (u:=328) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=1387) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=111) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=118) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=1154) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=1304) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=124) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=100) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=1026) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=68) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=1250) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=222) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=284) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=724) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=414) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=794) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=196) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=718) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=340) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=123) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=118) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=363) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=341) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=50) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=122) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=576) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=114) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=137) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=73589) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=202) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((project (u:=122) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=199) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=291) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=235) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=327) (Blocks.order 6) q check43 (by decide +kernel)).append
              (project (u:=158) (Blocks.order 6) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620)
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247) 12490 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((project (u:=68) (Blocks.order 7) q check6 (by decide +kernel)).append
              (project (u:=159) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((project (u:=71) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=5000) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=68) (Blocks.order 7) q check11 (by decide +kernel)).append
            (project (u:=169) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=62) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((project (u:=136) (Blocks.order 7) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((project (u:=142) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=87) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((project (u:=60) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=68) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=62) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=60) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((project (u:=142) (Blocks.order 7) q check34 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((project (u:=142) (Blocks.order 7) q check36 (by decide +kernel)).append
            ((project (u:=5994) (Blocks.order 7) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check38))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((skip_packet (Blocks.order 7) (selected q check43)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620)
      (-2566265463607862184568720689851061694072264940924863496621337803113647863491711730989030154439247) 1666 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((project (u:=475) (Blocks.order 8) q check8 (by decide +kernel)).append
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
            ((project (u:=294) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((project (u:=369) (Blocks.order 8) q check36 (by decide +kernel)).append
            ((project (u:=528) (Blocks.order 8) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater8

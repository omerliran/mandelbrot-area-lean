module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater54

/-!
# Individual orders in the later range, group 54
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater54
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832 966992 := by
  have q := later_sound
  exact (((((project (u:=694) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=4777) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=5604) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=18754) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=10809) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=1100) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=8766) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=543) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=56732) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=662) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=1767) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=321) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=20624) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=2081) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=2454) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=22740) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=1491) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=34044) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=1868) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=192687) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=3290) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=211609) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=4036) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=23307) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=1664) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=2388) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=6116) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=8497) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=59249) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=1703) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=5535) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=1576) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=4047) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=197378) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=4393) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=7471) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=5333) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=12530) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=11437) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=520) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=2474) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=3921) (Blocks.order 3) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832 343452 := by
  have q := later_sound
  exact (((((project (u:=12366) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=5455) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1992) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=12567) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3756) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=3052) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=481) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=3837) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=1679) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=12596) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=4670) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=2749) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=586) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=174929) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=2301) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=2948) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=952) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=12258) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=2000) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=1310) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=616) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=747) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=6700) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=21112) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=924) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=1659) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 4) (selected q check26)).append
            ((project (u:=3655) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=1497) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=223) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=3880) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=186) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=1537) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=351) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=1870) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=17224) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=6953) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=1112) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=2440) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=1729) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=125) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=5178) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=1250) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832 942952 := by
  have q := later_sound
  exact (((((project (u:=325322) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=540) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1171) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=809) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=340) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=6558) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=541) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=3930) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=324) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=488) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=6643) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=986) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=1844) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=105) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=1024) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=4917) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=726) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=525) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=684) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=84) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=1717) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=941) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=335) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=1543) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=467) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=10880) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=1188) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=1211) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=731) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=815) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=441457) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=7491) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=1181) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=502) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=690) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=126) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=1217) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=1242) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=2246) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=101116) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=5894) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=2357) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=44) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832 151786 := by
  have q := later_sound
  exact (((((project (u:=297) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=181) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=16621) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=1113) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=29341) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=129) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=405) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=28826) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=243) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=327) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=379) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=114) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=127) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=873) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=874) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            ((project (u:=217) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=107) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((project (u:=406) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check19)).append
              (project (u:=98) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=512) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=180) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=121) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=104) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=483) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=583) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((project (u:=24684) (Blocks.order 6) q check27 (by decide +kernel)).append
              (project (u:=294) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((project (u:=856) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check30)).append
              (project (u:=366) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((project (u:=48) (Blocks.order 6) q check32 (by decide +kernel)).append
            (project (u:=443) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((project (u:=431) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=173) (Blocks.order 6) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check36))))).append
        (((project (u:=195) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=389) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=30988) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=758) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((project (u:=9500) (Blocks.order 6) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832 25562 := by
  have q := later_sound
  exact (((((project (u:=58) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=1730) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=751) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=1267) (Blocks.order 7) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (project (u:=3409) (Blocks.order 7) q check9 (by decide +kernel)))))).append
      ((((project (u:=1779) (Blocks.order 7) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (skip_packet (Blocks.order 7) (selected q check17)))).append
          ((project (u:=2282) (Blocks.order 7) q check18 (by decide +kernel)).append
            ((project (u:=1990) (Blocks.order 7) q check19 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((project (u:=2644) (Blocks.order 7) q check26 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check27)).append
              (skip_packet (Blocks.order 7) (selected q check28)))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((skip_packet (Blocks.order 7) (selected q check30)).append
              (skip_packet (Blocks.order 7) (selected q check31)))))).append
      ((((project (u:=1913) (Blocks.order 7) q check32 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check33))).append
          ((project (u:=1769) (Blocks.order 7) q check34 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (skip_packet (Blocks.order 7) (selected q check36))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((project (u:=315) (Blocks.order 7) q check38 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check39)))).append
          ((project (u:=2881) (Blocks.order 7) q check40 (by decide +kernel)).append
            ((project (u:=2174) (Blocks.order 7) q check41 (by decide +kernel)).append
              (project (u:=600) (Blocks.order 7) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      669339624066134528550673930685490261467011771600091743843018441437279571442668226405781260802510
      684966985110187748121742777783240236965756590136556244719113264879024867070656847144880506770832 4577 := by
  have q := later_sound
  exact (((((project (u:=140) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=236) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((project (u:=110) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=285) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((project (u:=225) (Blocks.order 8) q check5 (by decide +kernel)).append
            (project (u:=157) (Blocks.order 8) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (project (u:=241) (Blocks.order 8) q check9 (by decide +kernel)))))).append
      ((((project (u:=204) (Blocks.order 8) q check10 (by decide +kernel)).append
            (project (u:=136) (Blocks.order 8) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((project (u:=145) (Blocks.order 8) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((project (u:=115) (Blocks.order 8) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17)))).append
          ((project (u:=190) (Blocks.order 8) q check18 (by decide +kernel)).append
            ((project (u:=179) (Blocks.order 8) q check19 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((project (u:=143) (Blocks.order 8) q check23 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check24)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((project (u:=436) (Blocks.order 8) q check26 (by decide +kernel)).append
            ((project (u:=94) (Blocks.order 8) q check27 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check28)))).append
          ((project (u:=228) (Blocks.order 8) q check29 (by decide +kernel)).append
            ((project (u:=127) (Blocks.order 8) q check30 (by decide +kernel)).append
              (project (u:=136) (Blocks.order 8) q check31 (by decide +kernel)))))).append
      ((((project (u:=106) (Blocks.order 8) q check32 (by decide +kernel)).append
            (project (u:=119) (Blocks.order 8) q check33 (by decide +kernel))).append
          ((project (u:=109) (Blocks.order 8) q check34 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (skip_packet (Blocks.order 8) (selected q check36))))).append
        (((skip_packet (Blocks.order 8) (selected q check37)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (project (u:=223) (Blocks.order 8) q check39 (by decide +kernel)))).append
          ((project (u:=138) (Blocks.order 8) q check40 (by decide +kernel)).append
            ((project (u:=150) (Blocks.order 8) q check41 (by decide +kernel)).append
              (project (u:=205) (Blocks.order 8) q check42 (by decide +kernel)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater54

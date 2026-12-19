module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater39

/-!
# Individual orders in the later range, group 39
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater39
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670)
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720) 5355911 := by
  have q := later_sound
  exact (((((project (u:=2538) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=5820) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4336) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=27606) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=9721) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=3744) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=38886) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=3054) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=32399) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=2878) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=10857) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=40596) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=3273) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=6646) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=5456) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=2361740) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=23117) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=7603) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=4927) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=3680) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=7333) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=2421) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=5059) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=31243) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=7271) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=2842) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=4386) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=5361) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2548545) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=37242) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=5332) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=9228) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=154) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=51) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=2920) (Blocks.order 3) q check34 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check35)))).append
          ((project (u:=3512) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=2436) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=8838) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=7098) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=2216) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=24919) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=29397) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=7327) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=1903) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670)
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720) 415212 := by
  have q := later_sound
  exact (((((project (u:=253) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=4302) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=476) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=3189) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1195) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2600) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=6152) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=2245) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1842) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=596) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=3627) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=3781) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=743) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=136467) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=2356) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=3467) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1271) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=3929) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=735) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=2544) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=592) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=199) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=646) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=4652) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=552) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=196560) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=752) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=2014) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=707) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=2380) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=2718) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=2990) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=457) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=219) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=373) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=79) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=347) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=379) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=1020) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=1429) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=960) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=4669) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=6111) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=2120) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=517) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670)
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720) 984677 := by
  have q := later_sound
  exact (((((project (u:=12559) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=378) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=232) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=328) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=258) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=184) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=570) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=512) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=464) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=11069) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=450) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=390) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=19142) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=184) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=166) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=235) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=222) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=340) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=7053) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=119) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=10) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=6090) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=196) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=11979) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=249) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=8955) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=543) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=257) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=103) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=568) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=10488) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=122) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=16534) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=3078) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=846584) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=10649) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=50) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=11865) (Blocks.order 5) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check38))))).append
        (((skip_packet (Blocks.order 5) (selected q check39)).append
            ((skip_packet (Blocks.order 5) (selected q check40)).append
              (project (u:=409) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=735) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=358) (Blocks.order 5) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670)
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720) 87346 := by
  have q := later_sound
  exact (((((project (u:=1152) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=617) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=685) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((project (u:=945) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=80) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=732) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=1526) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check13)).append
            ((project (u:=457) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=663) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=534) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check17)).append
              (project (u:=351) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=478) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=721) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=1561) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=77) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=528) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=1438) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=458) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=1437) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=1329) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=47) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=531) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=554) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=1676) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=1143) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=64845) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=1062) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check36)).append
            ((project (u:=1018) (Blocks.order 6) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check38))))).append
        (((project (u:=701) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check40)).append
              (skip_packet (Blocks.order 6) (selected q check41)))).append
          ((skip_packet (Blocks.order 6) (selected q check42)).append
            ((skip_packet (Blocks.order 6) (selected q check43)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670)
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720) 10653 := by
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
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=181) (Blocks.order 7) q check21 (by decide +kernel))))))).append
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
              (project (u:=4071) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((project (u:=60) (Blocks.order 7) q check33 (by decide +kernel)).append
            ((project (u:=3852) (Blocks.order 7) q check34 (by decide +kernel)).append
              (project (u:=2489) (Blocks.order 7) q check35 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check36)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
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
      (-440142854437036864235553485955039262756326261752063389062039723141573128576338846747388987566670)
      (-369164301977195654340566036659522373614068642698207509669310061705689648144949204542404351182720) 2081 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=210) (Blocks.order 8) q check4 (by decide +kernel))))).append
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
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((project (u:=215) (Blocks.order 8) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=766) (Blocks.order 8) q check33 (by decide +kernel)).append
            ((project (u:=390) (Blocks.order 8) q check34 (by decide +kernel)).append
              (project (u:=500) (Blocks.order 8) q check35 (by decide +kernel)))).append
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
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater39

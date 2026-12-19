module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater7

/-!
# Individual orders in the later range, group 7
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater7
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463)
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620) 1509460 := by
  have q := later_sound
  exact (((((project (u:=19620) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=27465) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=1428) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=23515) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=3588) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=5067) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=3373) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=1850) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=3700) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=3313) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=43798) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=492280) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=2611) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=117242) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=2043) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=2045) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=48253) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=1992) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=4304) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=2339) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=3087) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=4122) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=2419) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=11523) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=7335) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=540) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=2290) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=2284) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2593) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=98598) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=1379) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=367) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=2184) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=5731) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=3520) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=3699) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=13309) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=917) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=146277) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=4083) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=1804) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=3594) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=4447) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=18981) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=354551) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463)
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620) 442535 := by
  have q := later_sound
  exact (((((project (u:=9031) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=238646) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=3599) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2236) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=993) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=4215) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=1361) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=4497) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=45732) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=730) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=2623) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=544) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=5970) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=466) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=579) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=3853) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=10381) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=2629) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=12571) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=8070) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=445) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=10934) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=1497) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1031) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=413) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=939) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=443) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=314) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=136) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=5340) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=9143) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=11) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=312) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1152) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=376) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=1354) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=1364) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=6918) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=4677) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=8991) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=272) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=7199) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=2358) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=17010) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=1180) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463)
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620) 1274478 := by
  have q := later_sound
  exact (((((project (u:=568) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=370) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=953) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=611) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=6171) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=610) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=519) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=3798) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=403) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=165) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=159) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=2183) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=2450) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=447) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=949) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=297) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=1350) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=21318) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=1011) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=1230) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=553) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=1222) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1255) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=1733) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check24)).append
            ((skip_packet (Blocks.order 5) (selected q check25)).append
              (project (u:=3442) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=16722) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=3588) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=580) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=1185217) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=1253) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=2506) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 5) (selected q check33)).append
            ((project (u:=1090) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=1313) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=142) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=1075) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=460) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=843) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=1021) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=355) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=1276) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=1389) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=1881) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463)
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620) 122959 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=789) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=891) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=1560) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=123) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=228) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=421) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=153) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=164) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=86) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=186) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=96) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check14)).append
              (project (u:=518) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=949) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=1927) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((skip_packet (Blocks.order 6) (selected q check19)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (skip_packet (Blocks.order 6) (selected q check21))))))).append
    (((((project (u:=335) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=133) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=1449) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=106597) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=318) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=821) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=306) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((project (u:=952) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=968) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=1101) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check33)).append
            ((skip_packet (Blocks.order 6) (selected q check34)).append
              (project (u:=370) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=36) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check37)).append
              (skip_packet (Blocks.order 6) (selected q check38))))).append
        (((project (u:=122) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=14) (Blocks.order 6) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check41)))).append
          ((project (u:=849) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=275) (Blocks.order 6) q check43 (by decide +kernel)).append
              (project (u:=222) (Blocks.order 6) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463)
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620) 21680 := by
  have q := later_sound
  exact (((((project (u:=154) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((project (u:=85) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=87) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=4625) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (project (u:=96) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((project (u:=169) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((project (u:=177) (Blocks.order 7) q check17 (by decide +kernel)).append
              (project (u:=90) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=54) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=59) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=6802) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=68) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=154) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((project (u:=144) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=83) (Blocks.order 7) q check28 (by decide +kernel)).append
              (project (u:=4222) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((project (u:=111) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=4340) (Blocks.order 7) q check31 (by decide +kernel)).append
              (project (u:=41) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((skip_packet (Blocks.order 7) (selected q check36)).append
            ((project (u:=57) (Blocks.order 7) q check37 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check38))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((project (u:=62) (Blocks.order 7) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check43)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463)
      (-2612857136800404002429755337236384368964408150358631151489995330557895071597752464217971564113620) 3661 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((project (u:=397) (Blocks.order 8) q check8 (by decide +kernel)).append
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
            ((project (u:=260) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (project (u:=314) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=385) (Blocks.order 8) q check25 (by decide +kernel)).append
              (project (u:=396) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((project (u:=373) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (project (u:=599) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((project (u:=450) (Blocks.order 8) q check31 (by decide +kernel)).append
              (project (u:=231) (Blocks.order 8) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((skip_packet (Blocks.order 8) (selected q check36)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((project (u:=256) (Blocks.order 8) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater7

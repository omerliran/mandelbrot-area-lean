module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater11

/-!
# Individual orders in the later range, group 11
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater11
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470)
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497) 2733108 := by
  have q := later_sound
  exact (((((project (u:=2079) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3341) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4898) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=1240) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=2878) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=161454) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=3085) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=8671) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=2222) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=19506) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=1931) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=11509) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=2732) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=31844) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=2031) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=1021) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=1787513) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=2146) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=19630) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=35861) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=8815) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=7176) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=5828) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=1357) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=8145) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=6378) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=4775) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=11687) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2224) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=3803) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=8234) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=2649) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=21101) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=5389) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=463731) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=640) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=4909) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=853) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=1605) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=1302) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=30012) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=7246) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=3910) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=3138) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=12609) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470)
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497) 685786 := by
  have q := later_sound
  exact (((((project (u:=3814) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=654) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=470) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=156816) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=672) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=426) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=1041) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1237) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=2380) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=1241) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=243) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1220) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=3040) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=89785) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1235) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=3203) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=472) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=3527) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1636) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=2071) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=1699) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=1976) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=2543) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=2574) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1316) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=2405) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=2858) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=1335) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1698) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1979) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=716) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=686) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=39016) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1789) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=3536) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=2744) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=192401) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=135848) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=738) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=2031) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=2427) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=671) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=313) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=5458) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=1846) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470)
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497) 150757 := by
  have q := later_sound
  exact (((((project (u:=8022) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=5724) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=721) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1202) (Blocks.order 5) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check4))))).append
        (((project (u:=22306) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=691) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=303) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=856) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=792) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=6786) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=14899) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=353) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=4050) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=711) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=392) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=89) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=10184) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=485) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=224) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=6960) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=147) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=260) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=560) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=15408) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=243) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=528) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check27)).append
            ((project (u:=9922) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=187) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=212) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=2168) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=2402) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=486) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=158) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=1667) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=11406) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=326) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=9762) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=7420) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=307) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=85) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=495) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=761) (Blocks.order 5) q check43 (by decide +kernel)).append
              (project (u:=97) (Blocks.order 5) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470)
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497) 23354 := by
  have q := later_sound
  exact (((((project (u:=52) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=865) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=641) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=1149) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=1111) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=81) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((project (u:=358) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=3025) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check11)).append
            (project (u:=300) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=173) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=480) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=300) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=123) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=1003) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((project (u:=58) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=1247) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=356) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=1484) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=620) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=1585) (Blocks.order 6) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check26))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=694) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((project (u:=164) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=876) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=103) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=827) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=1061) (Blocks.order 6) q check34 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check35)))).append
          ((project (u:=740) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=570) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=1519) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((project (u:=675) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=367) (Blocks.order 6) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check41)))).append
          ((project (u:=747) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check43)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470)
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497) 1200 := by
  have q := later_sound
  exact (((((project (u:=36) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((project (u:=53) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=70) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((project (u:=60) (Blocks.order 7) q check9 (by decide +kernel)).append
              (project (u:=133) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=61) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((project (u:=72) (Blocks.order 7) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=156) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=55) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=93) (Blocks.order 7) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (project (u:=55) (Blocks.order 7) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (project (u:=113) (Blocks.order 7) q check35 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check36)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (skip_packet (Blocks.order 7) (selected q check38))))).append
        (((project (u:=58) (Blocks.order 7) q check39 (by decide +kernel)).append
            ((project (u:=58) (Blocks.order 7) q check40 (by decide +kernel)).append
              (project (u:=70) (Blocks.order 7) q check41 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((project (u:=57) (Blocks.order 7) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2474224986258325935798905185402709847813324355623521930518784214023683647824668292041332457217470)
      (-2440077735162235536471379184026482170817679514919054832005130828103666343585982941452337642723497) 300 := by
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
              (project (u:=300) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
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
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater11

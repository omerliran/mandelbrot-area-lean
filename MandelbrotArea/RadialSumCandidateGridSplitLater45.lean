module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater45

/-!
# Individual orders in the later range, group 45
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater45
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542)
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971) 1879627 := by
  have q := later_sound
  exact (((((project (u:=3543) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=1777) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4601) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=6257) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=24565) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=2307) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=20190) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=1939) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=19470) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=3026) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=25848) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=19816) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=739) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=6208) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=5319) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=1594241) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=18112) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=12299) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=3057) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=184) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=19112) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=2989) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=1130) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((skip_packet (Blocks.order 3) (selected q check23)).append
            ((project (u:=106) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=421) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=264) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=1212) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 3) (selected q check29)).append
            ((project (u:=36) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=35) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=26) (Blocks.order 3) q check32 (by decide +kernel)).append
            (skip_packet (Blocks.order 3) (selected q check33))).append
          ((project (u:=37) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=38) (Blocks.order 3) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check36))))).append
        (((skip_packet (Blocks.order 3) (selected q check37)).append
            ((project (u:=54) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=2918) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=1895) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=2405) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=73394) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542)
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971) 868434 := by
  have q := later_sound
  exact (((((project (u:=94386) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=3532) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=134643) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2144) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2037) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=3112) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=2392) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=2789) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=2357) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=1930) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=4537) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=305) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=4380) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=2488) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=2941) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=2450) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=1934) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=241) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=17832) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=3276) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=8348) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=140421) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=5056) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=83071) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=4358) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=23090) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=10158) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=1109) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=613) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=10551) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=1056) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=2898) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=4549) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=13005) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=28505) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=22858) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=3887) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=3163) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=198222) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=3624) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=3713) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=2285) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=4188) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542)
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971) 1140973 := by
  have q := later_sound
  exact (((((project (u:=5125) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=353) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=7786) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=474) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=705) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=589) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=309) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=619) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=7375) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=365) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=502) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=9088) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=438) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=558) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=323) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=6053) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=6510) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=258) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=8415) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=904) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=364) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=9080) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=336) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=331) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=5253) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=2029) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=746) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=14060) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=2656) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=997786) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=3122) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=14971) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=2344) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=884) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=11311) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=648) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=1881) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=1990) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=707) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=11264) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=909) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=854) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=698) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542)
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971) 179905 := by
  have q := later_sound
  exact (((((project (u:=416) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=407) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=378) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=1071) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((project (u:=603) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=520) (Blocks.order 6) q check8 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check9)))))).append
      ((((project (u:=478) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=659) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=537) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=384) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=417) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=308) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=1213) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=1756) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((project (u:=39298) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check19)).append
              (project (u:=906) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=430) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=721) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=674) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=697) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=301) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=857) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((project (u:=1446) (Blocks.order 6) q check27 (by decide +kernel)).append
              (project (u:=919) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((project (u:=62422) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=94) (Blocks.order 6) q check30 (by decide +kernel)).append
              (project (u:=1609) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((project (u:=841) (Blocks.order 6) q check32 (by decide +kernel)).append
            (project (u:=889) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((project (u:=772) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=155) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=262) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((project (u:=64) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=55409) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=528) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=1464) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check41)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542)
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971) 29148 := by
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
            ((project (u:=184) (Blocks.order 7) q check16 (by decide +kernel)).append
              (project (u:=2024) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((project (u:=2341) (Blocks.order 7) q check23 (by decide +kernel)).append
            ((project (u:=3440) (Blocks.order 7) q check24 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((project (u:=65) (Blocks.order 7) q check26 (by decide +kernel)).append
            ((project (u:=3458) (Blocks.order 7) q check27 (by decide +kernel)).append
              (project (u:=60) (Blocks.order 7) q check28 (by decide +kernel)))).append
          ((project (u:=3023) (Blocks.order 7) q check29 (by decide +kernel)).append
            ((project (u:=64) (Blocks.order 7) q check30 (by decide +kernel)).append
              (project (u:=55) (Blocks.order 7) q check31 (by decide +kernel)))))).append
      ((((project (u:=3999) (Blocks.order 7) q check32 (by decide +kernel)).append
            (project (u:=2796) (Blocks.order 7) q check33 (by decide +kernel))).append
          ((project (u:=32) (Blocks.order 7) q check34 (by decide +kernel)).append
            ((project (u:=4391) (Blocks.order 7) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check36))))).append
        (((project (u:=55) (Blocks.order 7) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (project (u:=2875) (Blocks.order 7) q check39 (by decide +kernel)))).append
          ((project (u:=286) (Blocks.order 7) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (skip_packet (Blocks.order 7) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542)
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971) 5599 := by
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
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            ((project (u:=101) (Blocks.order 8) q check16 (by decide +kernel)).append
              (project (u:=189) (Blocks.order 8) q check17 (by decide +kernel)))).append
          ((project (u:=113) (Blocks.order 8) q check18 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (project (u:=190) (Blocks.order 8) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (project (u:=207) (Blocks.order 8) q check22 (by decide +kernel))).append
          ((project (u:=128) (Blocks.order 8) q check23 (by decide +kernel)).append
            ((project (u:=264) (Blocks.order 8) q check24 (by decide +kernel)).append
              (project (u:=152) (Blocks.order 8) q check25 (by decide +kernel))))).append
        (((project (u:=439) (Blocks.order 8) q check26 (by decide +kernel)).append
            ((project (u:=281) (Blocks.order 8) q check27 (by decide +kernel)).append
              (project (u:=432) (Blocks.order 8) q check28 (by decide +kernel)))).append
          ((project (u:=132) (Blocks.order 8) q check29 (by decide +kernel)).append
            ((project (u:=387) (Blocks.order 8) q check30 (by decide +kernel)).append
              (project (u:=541) (Blocks.order 8) q check31 (by decide +kernel)))))).append
      ((((project (u:=503) (Blocks.order 8) q check32 (by decide +kernel)).append
            (project (u:=149) (Blocks.order 8) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check34)).append
            ((project (u:=571) (Blocks.order 8) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check36))))).append
        (((project (u:=422) (Blocks.order 8) q check37 (by decide +kernel)).append
            ((project (u:=256) (Blocks.order 8) q check38 (by decide +kernel)).append
              (project (u:=142) (Blocks.order 8) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check40)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater45

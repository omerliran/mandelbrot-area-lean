module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater44

/-!
# Individual orders in the later range, group 44
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater44
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198)
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542) 528240 := by
  have q := later_sound
  exact (((((project (u:=18764) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=6022) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=17940) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=3883) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=22220) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=17971) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=1381) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=34299) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=5346) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=32920) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=9246) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=20335) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=4848) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=1425) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=2176) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=1476) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=9057) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=24818) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=1360) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=22910) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=32897) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=8886) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=6512) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=6955) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=31716) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=1861) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=7706) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=7435) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=6311) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=5571) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=3291) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=6532) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=2109) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=5543) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=4616) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=7178) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=9998) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=2410) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=3148) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=49639) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=20179) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=30349) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=4266) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=4735) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198)
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542) 393443 := by
  have q := later_sound
  exact (((((project (u:=2730) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=4968) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=2256) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1342) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3471) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2057) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=2991) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=3520) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=683) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=3341) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=833) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=5211) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=2577) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=153829) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=3345) (Blocks.order 4) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check15))))).append
        (((project (u:=3066) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=147952) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=4093) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=2217) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=534) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=3656) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=926) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1366) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=3422) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=1294) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=1050) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=4403) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=2378) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=2789) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=768) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=613) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=882) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1890) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=1954) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=1070) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=769) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=969) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=2609) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=986) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=4557) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=1849) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=642) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=1585) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198)
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542) 82943 := by
  have q := later_sound
  exact (((((project (u:=416) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=304) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=415) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=9438) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=419) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=337) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=297) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=482) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=360) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=580) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=516) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=453) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=347) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=673) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=13470) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=233) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=385) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=443) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=12401) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=713) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=377) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=158) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=223) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=10332) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=407) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=179) (Blocks.order 5) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check26))))).append
        (((project (u:=10126) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=132) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=122) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=178) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=248) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=100) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=113) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=297) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=117) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=6567) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=8609) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=225) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=277) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=507) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=279) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=291) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=397) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198)
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542) 14052 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=662) (Blocks.order 6) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=639) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=677) (Blocks.order 6) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (project (u:=526) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check11)).append
            (skip_packet (Blocks.order 6) (selected q check12))).append
          ((project (u:=549) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=542) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=800) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((project (u:=1070) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((project (u:=1383) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (skip_packet (Blocks.order 6) (selected q check21))))))).append
    (((((project (u:=655) (Blocks.order 6) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check23))).append
          ((project (u:=925) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (skip_packet (Blocks.order 6) (selected q check26))))).append
        (((project (u:=858) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=619) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=74) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=610) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check31)).append
              (project (u:=448) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=512) (Blocks.order 6) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check34))).append
          ((project (u:=366) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check36)).append
              (project (u:=478) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((skip_packet (Blocks.order 6) (selected q check39)).append
              (skip_packet (Blocks.order 6) (selected q check40)))).append
          ((project (u:=478) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=664) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=517) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198)
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542) 485 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=63) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=70) (Blocks.order 7) q check6 (by decide +kernel)).append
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
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((project (u:=64) (Blocks.order 7) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((project (u:=60) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((project (u:=55) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=59) (Blocks.order 7) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((project (u:=57) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((project (u:=57) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-97106448982062898199855248203446902923752170772007714498279281489819740669592498254748131021198)
      (-54370055648782698304085234605301746890573758723726562893961844055920479370735414264652154903542) 211 := by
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
          ((project (u:=211) (Blocks.order 8) q check19 (by decide +kernel)).append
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
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater44

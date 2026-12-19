module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater24

/-!
# Individual orders in the later range, group 24
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater24
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306)
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346) 4410385 := by
  have q := later_sound
  exact (((((project (u:=20428) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=11949) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=1054) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=12435) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=399) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=665) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=895) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=29550) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=20270) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=13981) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=35428) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=997) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=26613) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=206059) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=3828) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=1894) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=9681) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=3983) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=19451) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=1256) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=2317) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=15647) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=9380) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=20922) (Blocks.order 3) q check23 (by decide +kernel)).append
              (project (u:=24807) (Blocks.order 3) q check24 (by decide +kernel))))).append
        (((project (u:=11648) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=1656) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=25532) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=5142) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=1020) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=2348) (Blocks.order 3) q check30 (by decide +kernel)).append
            (project (u:=12251) (Blocks.order 3) q check31 (by decide +kernel))).append
          ((project (u:=49506) (Blocks.order 3) q check32 (by decide +kernel)).append
            ((project (u:=11879) (Blocks.order 3) q check33 (by decide +kernel)).append
              (project (u:=29028) (Blocks.order 3) q check34 (by decide +kernel))))).append
        (((project (u:=54789) (Blocks.order 3) q check35 (by decide +kernel)).append
            (project (u:=3703496) (Blocks.order 3) q check36 (by decide +kernel))).append
          ((project (u:=4210) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=3991) (Blocks.order 3) q check38 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check39)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306)
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346) 499720 := by
  have q := later_sound
  exact (((((project (u:=2924) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1517) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 4) (selected q check2)).append
            ((project (u:=866) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2082) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=803) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=1036) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=2736) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=1980) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=3889) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=1268) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=21218) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=2943) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=1447) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=635) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=10439) (Blocks.order 4) q check15 (by decide +kernel)).append
            (project (u:=1102) (Blocks.order 4) q check16 (by decide +kernel))).append
          ((project (u:=9108) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=1072) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=3195) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=1262) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=2216) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=3325) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=31421) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=3054) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=3440) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=2225) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=1511) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=6863) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=7085) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=350689) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=655) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=2611) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=1589) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=2142) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=4235) (Blocks.order 4) q check35 (by decide +kernel)).append
            (project (u:=3564) (Blocks.order 4) q check36 (by decide +kernel))).append
          ((project (u:=892) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=681) (Blocks.order 4) q check38 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check39)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306)
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346) 1312343 := by
  have q := later_sound
  exact (((((project (u:=1312) (Blocks.order 5) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check1))).append
          ((project (u:=4800) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=19357) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1198152) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=2863) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=2610) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=24) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=97) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=78) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=440) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=1015) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=283) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=1399) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=625) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=1346) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=49) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=778) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=478) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=353) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=285) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=1316) (Blocks.order 5) q check21 (by decide +kernel))).append
          ((project (u:=2761) (Blocks.order 5) q check22 (by decide +kernel)).append
            ((project (u:=311) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=490) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=646) (Blocks.order 5) q check25 (by decide +kernel)).append
            (project (u:=419) (Blocks.order 5) q check26 (by decide +kernel))).append
          ((project (u:=334) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=14853) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=23134) (Blocks.order 5) q check29 (by decide +kernel)))))).append
      ((((project (u:=563) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=904) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=853) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((project (u:=409) (Blocks.order 5) q check33 (by decide +kernel)).append
              (project (u:=12871) (Blocks.order 5) q check34 (by decide +kernel))))).append
        (((project (u:=1042) (Blocks.order 5) q check35 (by decide +kernel)).append
            (project (u:=321) (Blocks.order 5) q check36 (by decide +kernel))).append
          ((project (u:=14412) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=260) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=100) (Blocks.order 5) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306)
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346) 131565 := by
  have q := later_sound
  exact (((((project (u:=281) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=114071) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=485) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=1737) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=966) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=1156) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=1056) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=15) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check8)).append
              (skip_packet (Blocks.order 6) (selected q check9)))))).append
      ((((project (u:=31) (Blocks.order 6) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((skip_packet (Blocks.order 6) (selected q check12)).append
            ((skip_packet (Blocks.order 6) (selected q check13)).append
              (project (u:=123) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            (skip_packet (Blocks.order 6) (selected q check16))).append
          ((skip_packet (Blocks.order 6) (selected q check17)).append
            ((skip_packet (Blocks.order 6) (selected q check18)).append
              (skip_packet (Blocks.order 6) (selected q check19))))))).append
    (((((project (u:=914) (Blocks.order 6) q check20 (by decide +kernel)).append
            (project (u:=221) (Blocks.order 6) q check21 (by decide +kernel))).append
          ((project (u:=161) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=214) (Blocks.order 6) q check23 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check24))))).append
        (((project (u:=59) (Blocks.order 6) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check26))).append
          ((project (u:=794) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=1052) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=809) (Blocks.order 6) q check29 (by decide +kernel)))))).append
      ((((project (u:=2623) (Blocks.order 6) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check31))).append
          ((project (u:=1158) (Blocks.order 6) q check32 (by decide +kernel)).append
            ((project (u:=94) (Blocks.order 6) q check33 (by decide +kernel)).append
              (project (u:=2030) (Blocks.order 6) q check34 (by decide +kernel))))).append
        (((project (u:=87) (Blocks.order 6) q check35 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check36))).append
          ((project (u:=689) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=739) (Blocks.order 6) q check38 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check39)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306)
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346) 20565 := by
  have q := later_sound
  exact (((((project (u:=83) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=7145) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=92) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=34) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=4018) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((project (u:=4626) (Blocks.order 7) q check5 (by decide +kernel)).append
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
            (skip_packet (Blocks.order 7) (selected q check16))).append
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
          ((project (u:=4297) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((project (u:=208) (Blocks.order 7) q check28 (by decide +kernel)).append
              (project (u:=39) (Blocks.order 7) q check29 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check30)).append
            (skip_packet (Blocks.order 7) (selected q check31))).append
          ((skip_packet (Blocks.order 7) (selected q check32)).append
            ((project (u:=23) (Blocks.order 7) q check33 (by decide +kernel)).append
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
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306)
      (-1494825014429925477799531299496291358457815402822263222193603266925998945098200335951670227276346) 3481 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=735) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=798) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((project (u:=416) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=201) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((project (u:=459) (Blocks.order 8) q check5 (by decide +kernel)).append
            (project (u:=237) (Blocks.order 8) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            (skip_packet (Blocks.order 8) (selected q check16))).append
          ((project (u:=297) (Blocks.order 8) q check17 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check18)).append
              (skip_packet (Blocks.order 8) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check20)).append
            (skip_packet (Blocks.order 8) (selected q check21))).append
          ((skip_packet (Blocks.order 8) (selected q check22)).append
            ((skip_packet (Blocks.order 8) (selected q check23)).append
              (skip_packet (Blocks.order 8) (selected q check24))))).append
        (((skip_packet (Blocks.order 8) (selected q check25)).append
            (skip_packet (Blocks.order 8) (selected q check26))).append
          ((project (u:=338) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check30)).append
            (skip_packet (Blocks.order 8) (selected q check31))).append
          ((skip_packet (Blocks.order 8) (selected q check32)).append
            ((skip_packet (Blocks.order 8) (selected q check33)).append
              (skip_packet (Blocks.order 8) (selected q check34))))).append
        (((skip_packet (Blocks.order 8) (selected q check35)).append
            (skip_packet (Blocks.order 8) (selected q check36))).append
          ((skip_packet (Blocks.order 8) (selected q check37)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (skip_packet (Blocks.order 8) (selected q check39)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater24

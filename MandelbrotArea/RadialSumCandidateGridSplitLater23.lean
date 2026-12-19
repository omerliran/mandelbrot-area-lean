module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater23

/-!
# Individual orders in the later range, group 23
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater23
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824)
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306) 1063008 := by
  have q := later_sound
  exact (((((project (u:=9176) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=4841) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=2456) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=498) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=2218) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=3969) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=7125) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=7728) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=13801) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=1424) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=3122) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=22071) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=3889) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=5563) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=4130) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=55265) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=3014) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=2643) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=15134) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=5045) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=134622) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=23640) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=4219) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=7582) (Blocks.order 3) q check23 (by decide +kernel)).append
              (project (u:=1770) (Blocks.order 3) q check24 (by decide +kernel))))).append
        (((project (u:=8007) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=3655) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=40915) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2408) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=10283) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=7003) (Blocks.order 3) q check30 (by decide +kernel)).append
            (project (u:=1974) (Blocks.order 3) q check31 (by decide +kernel))).append
          ((project (u:=17832) (Blocks.order 3) q check32 (by decide +kernel)).append
            ((project (u:=493985) (Blocks.order 3) q check33 (by decide +kernel)).append
              (project (u:=8179) (Blocks.order 3) q check34 (by decide +kernel))))).append
        (((project (u:=13385) (Blocks.order 3) q check35 (by decide +kernel)).append
            (project (u:=71825) (Blocks.order 3) q check36 (by decide +kernel))).append
          ((project (u:=17514) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=16878) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=4220) (Blocks.order 3) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824)
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306) 421352 := by
  have q := later_sound
  exact (((((project (u:=754) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=3785) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1187) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=301) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=752) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2241) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=3468) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=876) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=9166) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=285) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=2213) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=420) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=178) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=31230) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=4983) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=345) (Blocks.order 4) q check15 (by decide +kernel)).append
            (project (u:=1527) (Blocks.order 4) q check16 (by decide +kernel))).append
          ((project (u:=2330) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=1699) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=13491) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=545) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=2641) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=1820) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=1120) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=241875) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=1619) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=2750) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=834) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=3253) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1284) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=1562) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=47841) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=940) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=1785) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=1474) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=6732) (Blocks.order 4) q check35 (by decide +kernel)).append
            (project (u:=9863) (Blocks.order 4) q check36 (by decide +kernel))).append
          ((project (u:=5855) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=4574) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=1754) (Blocks.order 4) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824)
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306) 82296 := by
  have q := later_sound
  exact (((((project (u:=507) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1820) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=567) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=147) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=724) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=116) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=2476) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=844) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=82) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=14927) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=147) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=147) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=2791) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=19) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=755) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=349) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=189) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=649) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=666) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=1098) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=994) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=2000) (Blocks.order 5) q check21 (by decide +kernel))).append
          ((project (u:=925) (Blocks.order 5) q check22 (by decide +kernel)).append
            ((project (u:=22657) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=393) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=293) (Blocks.order 5) q check25 (by decide +kernel)).append
            (project (u:=1815) (Blocks.order 5) q check26 (by decide +kernel))).append
          ((project (u:=481) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=640) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=67) (Blocks.order 5) q check29 (by decide +kernel)))))).append
      ((((project (u:=14314) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=312) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=188) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((project (u:=3538) (Blocks.order 5) q check33 (by decide +kernel)).append
              (project (u:=119) (Blocks.order 5) q check34 (by decide +kernel))))).append
        (((project (u:=214) (Blocks.order 5) q check35 (by decide +kernel)).append
            (project (u:=3030) (Blocks.order 5) q check36 (by decide +kernel))).append
          ((project (u:=735) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=428) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=133) (Blocks.order 5) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824)
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306) 91126 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=103) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=869) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=116) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=903) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=253) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check7)).append
            ((project (u:=115) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=1337) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=26) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=717) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=240) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=217) (Blocks.order 6) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check14))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            (project (u:=15) (Blocks.order 6) q check16 (by decide +kernel))).append
          ((project (u:=76410) (Blocks.order 6) q check17 (by decide +kernel)).append
            ((project (u:=80) (Blocks.order 6) q check18 (by decide +kernel)).append
              (project (u:=16) (Blocks.order 6) q check19 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check20)).append
            (project (u:=162) (Blocks.order 6) q check21 (by decide +kernel))).append
          ((project (u:=146) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=1444) (Blocks.order 6) q check23 (by decide +kernel)).append
              (project (u:=756) (Blocks.order 6) q check24 (by decide +kernel))))).append
        (((project (u:=925) (Blocks.order 6) q check25 (by decide +kernel)).append
            (project (u:=497) (Blocks.order 6) q check26 (by decide +kernel))).append
          ((project (u:=170) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check28)).append
              (skip_packet (Blocks.order 6) (selected q check29)))))).append
      ((((project (u:=281) (Blocks.order 6) q check30 (by decide +kernel)).append
            (project (u:=3432) (Blocks.order 6) q check31 (by decide +kernel))).append
          ((project (u:=320) (Blocks.order 6) q check32 (by decide +kernel)).append
            ((project (u:=269) (Blocks.order 6) q check33 (by decide +kernel)).append
              (project (u:=98) (Blocks.order 6) q check34 (by decide +kernel))))).append
        (((project (u:=843) (Blocks.order 6) q check35 (by decide +kernel)).append
            (project (u:=217) (Blocks.order 6) q check36 (by decide +kernel))).append
          ((project (u:=27) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check38)).append
              (project (u:=122) (Blocks.order 6) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824)
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306) 20722 := by
  have q := later_sound
  exact (((((project (u:=3942) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((project (u:=56) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=82) (Blocks.order 7) q check5 (by decide +kernel)).append
            (project (u:=122) (Blocks.order 7) q check6 (by decide +kernel))).append
          ((project (u:=4587) (Blocks.order 7) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (project (u:=205) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            (project (u:=6871) (Blocks.order 7) q check16 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check17)).append
            ((skip_packet (Blocks.order 7) (selected q check18)).append
              (skip_packet (Blocks.order 7) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check20)).append
            (skip_packet (Blocks.order 7) (selected q check21))).append
          ((skip_packet (Blocks.order 7) (selected q check22)).append
            ((skip_packet (Blocks.order 7) (selected q check23)).append
              (skip_packet (Blocks.order 7) (selected q check24))))).append
        (((skip_packet (Blocks.order 7) (selected q check25)).append
            (project (u:=28) (Blocks.order 7) q check26 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))))).append
      ((((project (u:=4661) (Blocks.order 7) q check30 (by decide +kernel)).append
            (project (u:=168) (Blocks.order 7) q check31 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check32)).append
            ((skip_packet (Blocks.order 7) (selected q check33)).append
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
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824)
      (-1550978627345600775527646811960975568837562277815386872973207448932177758860674538049081705375306) 3436 := by
  have q := later_sound
  exact (((((project (u:=250) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((project (u:=244) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=285) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (project (u:=419) (Blocks.order 8) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((project (u:=284) (Blocks.order 8) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            (project (u:=441) (Blocks.order 8) q check16 (by decide +kernel))).append
          ((project (u:=531) (Blocks.order 8) q check17 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check18)).append
              (skip_packet (Blocks.order 8) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check20)).append
            (skip_packet (Blocks.order 8) (selected q check21))).append
          ((skip_packet (Blocks.order 8) (selected q check22)).append
            ((project (u:=299) (Blocks.order 8) q check23 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check24))))).append
        (((skip_packet (Blocks.order 8) (selected q check25)).append
            (skip_packet (Blocks.order 8) (selected q check26))).append
          ((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))))).append
      ((((project (u:=392) (Blocks.order 8) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check31))).append
          ((skip_packet (Blocks.order 8) (selected q check32)).append
            ((skip_packet (Blocks.order 8) (selected q check33)).append
              (skip_packet (Blocks.order 8) (selected q check34))))).append
        (((skip_packet (Blocks.order 8) (selected q check35)).append
            (skip_packet (Blocks.order 8) (selected q check36))).append
          ((project (u:=291) (Blocks.order 8) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (skip_packet (Blocks.order 8) (selected q check39)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater23

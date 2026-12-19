module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater41

/-!
# Individual orders in the later range, group 41
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater41
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905)
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414) 1526240 := by
  have q := later_sound
  exact (((((project (u:=10928) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=6372) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=452) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=16039) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=26109) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=1128) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=2260) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=3118) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=24341) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=1559) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=6679) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=2429) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=2112) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=22533) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=1204) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=11691) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=7429) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=1394) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=27475) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=2376) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=8310) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=7469) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=29385) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=3060) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=1266) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=5385) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=3644) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=22586) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=15670) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=4505) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=5355) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=2219) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=3128) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=6117) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=14744) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=6408) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=1150434) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=3717) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=18966) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=2140) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=5558) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=5092) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=2039) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=21415) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905)
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414) 495200 := by
  have q := later_sound
  exact (((((project (u:=2262) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=2076) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1342) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2390) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2370) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2314) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=3125) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1670) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=4531) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=588) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=2067) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=1661) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=2573) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=132574) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1756) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=1066) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1085) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=4125) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=135643) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=696) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=1806) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=1087) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=4019) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=746) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=424) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=2792) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=94814) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=1576) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1778) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=556) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=1605) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1545) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=3860) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=428) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=1917) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=2014) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=54476) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=5519) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=1608) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=2427) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=1703) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=539) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=501) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=1546) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905)
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414) 137216 := by
  have q := later_sound
  exact (((((project (u:=126) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=91) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=260) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=384) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=328) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=10175) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=627) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=317) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=724) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=10717) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=429) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=9388) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=8038) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=517) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=369) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=19) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=245) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=10271) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=514) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=168) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=150) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=8616) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=563) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=77) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=9230) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=163) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=5374) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=388) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=354) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=6982) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=1440) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=6373) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=411) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=4396) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=110) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=296) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=2597) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=464) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=181) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=4444) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=106) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=15036) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=15469) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=289) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905)
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414) 24395 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=419) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=1135) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=830) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=592) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=574) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=1615) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=716) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=1039) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check13)).append
            ((project (u:=453) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=529) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((project (u:=1200) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=454) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=509) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=636) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=1052) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=526) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=785) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=1503) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=480) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=554) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=816) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=81) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=903) (Blocks.order 6) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check32)))))).append
      ((((project (u:=1156) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=310) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=282) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=497) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=1032) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((project (u:=634) (Blocks.order 6) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check40)))).append
          ((project (u:=2070) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=1013) (Blocks.order 6) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905)
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414) 408 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=58) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (project (u:=53) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((project (u:=124) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((project (u:=56) (Blocks.order 7) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=59) (Blocks.order 7) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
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
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((project (u:=58) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-292123684950697817442158788022910021662192195239798634067549709744271764179909374356735736045905)
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414) 183 := by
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
            ((project (u:=183) (Blocks.order 8) q check25 (by decide +kernel)).append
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
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater41

module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater33

/-!
# Individual orders in the later range, group 33
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater33
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389)
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040) 4555244 := by
  have q := later_sound
  exact (((((project (u:=5359) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3619) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4128) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=2304) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1304) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=4344) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=13308) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=73537) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=9238) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=3141455) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=12407) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=1951) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=1983) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=2839) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=721) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=13224) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=121016) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=2055) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=5083) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=2232) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=833) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=25546) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=1444) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=22585) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=6649) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=6648) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=10388) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=1542) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=13710) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=2718) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=467375) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=5001) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=12475) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=42674) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=1704) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=10381) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=1884) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=5639) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=3241) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=354118) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=128326) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=6917) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=1033) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=306) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389)
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040) 593441 := by
  have q := later_sound
  exact (((((project (u:=741) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1908) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=552) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1367) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=177527) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=993) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=295) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=3987) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=2023) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=408) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1182) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=4922) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=8771) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=368) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=2782) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=30561) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=1488) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=823) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=85) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=1111) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=2073) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=13048) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=82) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1186) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1431) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=825) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=31482) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 4) (selected q check27)).append
            ((project (u:=1471) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=3372) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=1149) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1576) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=5551) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1389) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=2226) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=287) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=26544) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=924) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=9575) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1618) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=5473) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=212238) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=1029) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=26998) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389)
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040) 1052979 := by
  have q := later_sound
  exact (((((project (u:=1612) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=87) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=20651) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=8836) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=545) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=187) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=481) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=723) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=375) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=24378) (Blocks.order 5) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check10)))))).append
      ((((project (u:=919) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=14771) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=2687) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=853) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=657) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=714) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=327) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=1162) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=1342) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=4771) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=230) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=914654) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=895) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=2004) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=253) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=72) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=1376) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=2087) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=425) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check30)).append
            ((project (u:=2618) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=177) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=287) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=4796) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=968) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=18428) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=640) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=11736) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=67) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=375) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=1442) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=1190) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=2181) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389)
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040) 153379 := by
  have q := later_sound
  exact (((((project (u:=132) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=5186) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=517) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=1318) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((project (u:=974) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=748) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((project (u:=1304) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=176) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=1353) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=924) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=50035) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=198) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=106) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=110) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=113) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=957) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=333) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (skip_packet (Blocks.order 6) (selected q check21))))))).append
    (((((project (u:=991) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=1947) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=310) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=75519) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=244) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=196) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=734) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=134) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=99) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check31)).append
              (project (u:=92) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=219) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=1623) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=1569) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=171) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=606) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=863) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((project (u:=105) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=204) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=1723) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=1214) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=332) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389)
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040) 26073 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=625) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=26) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=59) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=127) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=65) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((project (u:=63) (Blocks.order 7) q check9 (by decide +kernel)).append
              (project (u:=40) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((project (u:=2513) (Blocks.order 7) q check11 (by decide +kernel)).append
            (project (u:=53) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (project (u:=4782) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((project (u:=4362) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=88) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (project (u:=63) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((project (u:=5863) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=192) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((project (u:=57) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=2646) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((project (u:=58) (Blocks.order 7) q check31 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (project (u:=213) (Blocks.order 7) q check34 (by decide +kernel))).append
          ((project (u:=141) (Blocks.order 7) q check35 (by decide +kernel)).append
            ((project (u:=55) (Blocks.order 7) q check36 (by decide +kernel)).append
              (project (u:=56) (Blocks.order 7) q check37 (by decide +kernel))))).append
        (((project (u:=72) (Blocks.order 7) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (project (u:=57) (Blocks.order 7) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((project (u:=3740) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389)
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040) 4964 := by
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
      ((((project (u:=112) (Blocks.order 8) q check11 (by decide +kernel)).append
            (project (u:=464) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((project (u:=548) (Blocks.order 8) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((project (u:=244) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((project (u:=285) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((project (u:=501) (Blocks.order 8) q check20 (by decide +kernel)).append
              (project (u:=597) (Blocks.order 8) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((project (u:=517) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (project (u:=432) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((project (u:=189) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=304) (Blocks.order 8) q check33 (by decide +kernel)).append
            (project (u:=287) (Blocks.order 8) q check34 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((project (u:=190) (Blocks.order 8) q check42 (by decide +kernel)).append
              (project (u:=294) (Blocks.order 8) q check43 (by decide +kernel)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater33

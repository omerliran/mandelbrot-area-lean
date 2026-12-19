module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater16

/-!
# Individual orders in the later range, group 16
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater16
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990)
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413) 841136 := by
  have q := later_sound
  exact (((((project (u:=1514) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=305) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=148) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=391) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=161) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=762) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=1826) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=1632) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=1780) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=3808) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=3541) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=47565) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=3941) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=4913) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=11308) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=496) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=400) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=16155) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=351) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=5198) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=443) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=36223) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=11388) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=2622) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=110044) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=3467) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=3158) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=5924) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=1568) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=33505) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=18300) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=334578) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=1338) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=6088) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=15837) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=1287) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=89227) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=1194) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=27151) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=6330) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=1930) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=2196) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=4824) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=16319) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990)
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413) 515446 := by
  have q := later_sound
  exact (((((project (u:=2632) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=20795) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=8074) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1862) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=332) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=543) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=512) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=2347) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=1715) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=1447) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=5202) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=15728) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=733) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=27959) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1813) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=2294) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=19347) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=5405) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=7042) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=134456) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=7881) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=2910) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=1082) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=586) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1272) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=7713) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=22028) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=904) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1420) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=2507) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=1977) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=419) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=2559) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=21688) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=3130) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=792) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=915) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=4899) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=2051) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=6637) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=1347) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=154884) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=1019) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=4588) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990)
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413) 738132 := by
  have q := later_sound
  exact (((((project (u:=560) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1475) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=600) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1274) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=7659) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1284) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=637175) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=988) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=1378) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=8154) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=1831) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=2961) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=126) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=1705) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=10797) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=641) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=602) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=2658) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=450) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=2122) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=7328) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=375) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=145) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=10956) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=318) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=811) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=13050) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=148) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=640) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=1627) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=157) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=390) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=1591) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=1231) (Blocks.order 5) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check34))).append
          ((project (u:=648) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check36)).append
              (project (u:=2326) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=274) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=1996) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=96) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=396) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=628) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=8561) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990)
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413) 200699 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=300) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=792) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=153) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=998) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=140) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=29774) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=420) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=1902) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=217) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=549) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=157) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=712) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=367) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=675) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=855) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=143) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=55) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=697) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=45547) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=710) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=443) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=350) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=626) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=95) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=133) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=1163) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=120) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=143) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check30)).append
            ((project (u:=231) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=51499) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=1410) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=54) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=55424) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=917) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=138) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((project (u:=321) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=564) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=104) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=1364) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=437) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990)
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413) 32941 := by
  have q := later_sound
  exact (((((project (u:=3401) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=59) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=2342) (Blocks.order 7) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((project (u:=1353) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((project (u:=2318) (Blocks.order 7) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=3096) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=3222) (Blocks.order 7) q check14 (by decide +kernel)).append
              (project (u:=72) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((project (u:=3478) (Blocks.order 7) q check16 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=2445) (Blocks.order 7) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((project (u:=3862) (Blocks.order 7) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((project (u:=58) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((project (u:=61) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((project (u:=2957) (Blocks.order 7) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((project (u:=4142) (Blocks.order 7) q check36 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((project (u:=75) (Blocks.order 7) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((skip_packet (Blocks.order 7) (selected q check42)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2135160555448791502327910013963905928692205538052747898454836289100135577253428923022132492392990)
      (-2106332728035378627020334547983264636364565394342417091592966963141869652101932558973354705433413) 7066 := by
  have q := later_sound
  exact (((((project (u:=462) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((project (u:=225) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((project (u:=128) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=171) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((project (u:=386) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((project (u:=368) (Blocks.order 8) q check6 (by decide +kernel)).append
              (project (u:=277) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=156) (Blocks.order 8) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (project (u:=346) (Blocks.order 8) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (project (u:=424) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (project (u:=466) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((project (u:=209) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((project (u:=212) (Blocks.order 8) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((project (u:=334) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((project (u:=124) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((project (u:=343) (Blocks.order 8) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((project (u:=260) (Blocks.order 8) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((project (u:=227) (Blocks.order 8) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((project (u:=148) (Blocks.order 8) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=396) (Blocks.order 8) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((project (u:=215) (Blocks.order 8) q check35 (by decide +kernel)).append
            ((project (u:=185) (Blocks.order 8) q check36 (by decide +kernel)).append
              (project (u:=535) (Blocks.order 8) q check37 (by decide +kernel))))).append
        (((project (u:=255) (Blocks.order 8) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (project (u:=214) (Blocks.order 8) q check40 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater16

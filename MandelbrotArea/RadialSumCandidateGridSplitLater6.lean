module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater6

/-!
# Individual orders in the later range, group 6
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater6
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183)
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463) 666159 := by
  have q := later_sound
  exact (((((project (u:=1671) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3335) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=3841) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=113450) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=3280) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=8517) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=1475) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=46348) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=3002) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=3353) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=20203) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=11193) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=11354) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=4242) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=5761) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=774) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=810) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=2208) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=2987) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=3475) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=9800) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=9059) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=3879) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=13869) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=6270) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=6031) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=29229) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=4155) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=12573) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=4477) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=51802) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=4994) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=5216) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=28258) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=2018) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=2377) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=9267) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=5004) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=153524) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=2824) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=47300) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=2184) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=770) (Blocks.order 3) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183)
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463) 355162 := by
  have q := later_sound
  exact (((((project (u:=190621) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=2706) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1576) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1056) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=8548) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=904) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=533) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=1801) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=2716) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=25783) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1458) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=7299) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=910) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=3943) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=1695) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=276) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=531) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=676) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1954) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=2087) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=3382) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=925) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=8582) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=1819) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1040) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=3465) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=526) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=3897) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=31911) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=5007) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=2172) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1068) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=1374) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=1994) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=1158) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=1881) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=14454) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=1460) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=744) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=5183) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=4543) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=746) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=626) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=132) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183)
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463) 95758 := by
  have q := later_sound
  exact (((((project (u:=441) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=11776) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1859) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=684) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=750) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check5)).append
            ((skip_packet (Blocks.order 5) (selected q check6)).append
              (project (u:=340) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=725) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=1547) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=12170) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=310) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=524) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=2395) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=594) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=88) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=775) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=4272) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=149) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=1983) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=267) (Blocks.order 5) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check21))))))).append
    (((((project (u:=882) (Blocks.order 5) q check22 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check23))).append
          ((project (u:=15342) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check25)).append
              (project (u:=178) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=3385) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=283) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=57) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=818) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=3818) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=26) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=204) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=484) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=838) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=80) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=276) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=1508) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=404) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=2226) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=647) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=22653) (Blocks.order 5) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183)
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463) 150912 := by
  have q := later_sound
  exact (((((project (u:=1457) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=618) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=171) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((project (u:=60480) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=1752) (Blocks.order 6) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((project (u:=278) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=874) (Blocks.order 6) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check12))).append
          ((project (u:=235) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=763) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=99) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=322) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=102) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=1037) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=295) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (project (u:=752) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check22)).append
            (project (u:=116) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=1438) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (project (u:=185) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((project (u:=218) (Blocks.order 6) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check29)))).append
          ((project (u:=125) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=987) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=2323) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=74609) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=107) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check35)).append
            ((skip_packet (Blocks.order 6) (selected q check36)).append
              (skip_packet (Blocks.order 6) (selected q check37))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((skip_packet (Blocks.order 6) (selected q check39)).append
              (project (u:=160) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=1409) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check42)).append
              (skip_packet (Blocks.order 6) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183)
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463) 20937 := by
  have q := later_sound
  exact (((((project (u:=60) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=58) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((project (u:=151) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=3705) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=55) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (project (u:=59) (Blocks.order 7) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (project (u:=3894) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (project (u:=56) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (project (u:=83) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((project (u:=4754) (Blocks.order 7) q check20 (by decide +kernel)).append
              (project (u:=224) (Blocks.order 7) q check21 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((project (u:=146) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((project (u:=71) (Blocks.order 7) q check30 (by decide +kernel)).append
            ((project (u:=7274) (Blocks.order 7) q check31 (by decide +kernel)).append
              (project (u:=61) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((project (u:=57) (Blocks.order 7) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((project (u:=67) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((project (u:=162) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2689025237801422600766337514288789240015451745584152009834800744844407778457183800731708996809183)
      (-2653809758095074441255734598729582940498980690685481951384643916288030127369350756088693982007463) 3980 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=281) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=296) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((project (u:=375) (Blocks.order 8) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((project (u:=287) (Blocks.order 8) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (project (u:=243) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((project (u:=242) (Blocks.order 8) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((project (u:=286) (Blocks.order 8) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((project (u:=431) (Blocks.order 8) q check20 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((skip_packet (Blocks.order 8) (selected q check24)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((project (u:=283) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((project (u:=453) (Blocks.order 8) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=533) (Blocks.order 8) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((skip_packet (Blocks.order 8) (selected q check39)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((skip_packet (Blocks.order 8) (selected q check41)).append
            ((project (u:=270) (Blocks.order 8) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater6

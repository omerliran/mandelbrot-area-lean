module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater62

/-!
# Individual orders in the later range, group 62
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater62
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 1397220 := by
  have q := later_sound
  exact (((((project (u:=4609) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=12618) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=22315) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=1870) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=3246) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=11470) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=3149) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=13819) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=22862) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=3291) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=4229) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=2963) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=29908) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=16385) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=7009) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=1805) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=11189) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=17252) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=5718) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=2018) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=7990) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=141540) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=3338) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=120788) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=10627) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=3711) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=677688) (Blocks.order 3) q check26 (by decide +kernel)).append
            (project (u:=16303) (Blocks.order 3) q check27 (by decide +kernel))).append
          ((project (u:=4302) (Blocks.order 3) q check28 (by decide +kernel)).append
            ((project (u:=4086) (Blocks.order 3) q check29 (by decide +kernel)).append
              (project (u:=5793) (Blocks.order 3) q check30 (by decide +kernel)))))).append
      ((((project (u:=3198) (Blocks.order 3) q check31 (by decide +kernel)).append
            (project (u:=4000) (Blocks.order 3) q check32 (by decide +kernel))).append
          ((project (u:=3751) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=87546) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=6165) (Blocks.order 3) q check35 (by decide +kernel))))).append
        (((project (u:=5967) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=6663) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=29962) (Blocks.order 3) q check38 (by decide +kernel)))).append
          ((project (u:=45711) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=8847) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=1519) (Blocks.order 3) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 346033 := by
  have q := later_sound
  exact (((((project (u:=12520) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1154) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1212) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=67947) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1805) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=721) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=10886) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=731) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=1465) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=4452) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=944) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=1201) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=12235) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=983) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=1069) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=11240) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=43921) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=2507) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=1308) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=52064) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=9096) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=1220) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=1558) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=7019) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=1332) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=2064) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=975) (Blocks.order 4) q check26 (by decide +kernel)).append
            (project (u:=664) (Blocks.order 4) q check27 (by decide +kernel))).append
          ((project (u:=32982) (Blocks.order 4) q check28 (by decide +kernel)).append
            ((project (u:=11359) (Blocks.order 4) q check29 (by decide +kernel)).append
              (project (u:=9844) (Blocks.order 4) q check30 (by decide +kernel)))))).append
      ((((project (u:=551) (Blocks.order 4) q check31 (by decide +kernel)).append
            (project (u:=13763) (Blocks.order 4) q check32 (by decide +kernel))).append
          ((project (u:=758) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=4481) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=1087) (Blocks.order 4) q check35 (by decide +kernel))))).append
        (((project (u:=1773) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=3464) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=4018) (Blocks.order 4) q check38 (by decide +kernel)))).append
          ((project (u:=5948) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=1712) (Blocks.order 4) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check41)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 86674 := by
  have q := later_sound
  exact (((((project (u:=662) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1168) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=142) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=910) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=8782) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=729) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=67) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=1128) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=1565) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=4703) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=383) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=3507) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=706) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=5896) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=3440) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=671) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=11802) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=915) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=158) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=3844) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=427) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=4035) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=461) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=378) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=4231) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=843) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=2443) (Blocks.order 5) q check26 (by decide +kernel)).append
            (project (u:=3107) (Blocks.order 5) q check27 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check28)).append
            ((project (u:=4242) (Blocks.order 5) q check29 (by decide +kernel)).append
              (project (u:=1371) (Blocks.order 5) q check30 (by decide +kernel)))))).append
      ((((project (u:=629) (Blocks.order 5) q check31 (by decide +kernel)).append
            (project (u:=1697) (Blocks.order 5) q check32 (by decide +kernel))).append
          ((project (u:=894) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=810) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=598) (Blocks.order 5) q check35 (by decide +kernel))))).append
        (((project (u:=3744) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=1213) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=1692) (Blocks.order 5) q check38 (by decide +kernel)))).append
          ((project (u:=1108) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=1435) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=138) (Blocks.order 5) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 11696 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (project (u:=63) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=269) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=862) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=64) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=482) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=106) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=43) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=245) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=368) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=612) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check12)).append
            ((project (u:=947) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=493) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=490) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=719) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=1267) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check18)).append
            ((project (u:=564) (Blocks.order 6) q check19 (by decide +kernel)).append
              (project (u:=220) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=245) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=241) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=226) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=272) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=418) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=367) (Blocks.order 6) q check26 (by decide +kernel)).append
            (project (u:=515) (Blocks.order 6) q check27 (by decide +kernel))).append
          ((project (u:=229) (Blocks.order 6) q check28 (by decide +kernel)).append
            ((project (u:=287) (Blocks.order 6) q check29 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check30)))))).append
      ((((project (u:=112) (Blocks.order 6) q check31 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check32))).append
          ((skip_packet (Blocks.order 6) (selected q check33)).append
            ((skip_packet (Blocks.order 6) (selected q check34)).append
              (project (u:=38) (Blocks.order 6) q check35 (by decide +kernel))))).append
        (((project (u:=372) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=191) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=159) (Blocks.order 6) q check38 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check39)).append
            ((project (u:=210) (Blocks.order 6) q check40 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check41)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 413 := by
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
            ((project (u:=104) (Blocks.order 7) q check13 (by decide +kernel)).append
              (project (u:=40) (Blocks.order 7) q check14 (by decide +kernel))))).append
        (((project (u:=84) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((project (u:=136) (Blocks.order 7) q check16 (by decide +kernel)).append
              (project (u:=49) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            (skip_packet (Blocks.order 7) (selected q check27))).append
          ((skip_packet (Blocks.order 7) (selected q check28)).append
            ((skip_packet (Blocks.order 7) (selected q check29)).append
              (skip_packet (Blocks.order 7) (selected q check30)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check31)).append
            (skip_packet (Blocks.order 7) (selected q check32))).append
          ((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35))))).append
        (((skip_packet (Blocks.order 7) (selected q check36)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (skip_packet (Blocks.order 7) (selected q check38)))).append
          ((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 0 := by
  exact skip_packet (Blocks.order 8) proof


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater62

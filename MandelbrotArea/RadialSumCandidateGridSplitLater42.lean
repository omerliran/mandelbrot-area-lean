module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater42

/-!
# Individual orders in the later range, group 42
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater42
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414)
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545) 2546814 := by
  have q := later_sound
  exact (((((project (u:=4236) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=7300) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=2024) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=14298) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=19486) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=28941) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=5601) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=10806) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=29553) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=30538) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=3300) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=1241) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=6929) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=885) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=6030) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=248) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=5900) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=2377) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=27436) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=2237) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=2367) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=5979) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=53701) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=2800) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=9052) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=1537) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=5870) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=2183) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=30088) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=1794206) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=19662) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=1866) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=27842) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=5419) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=545) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=13546) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=7479) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=18852) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=4454) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=6756) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=123) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=4014) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=319107) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414)
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545) 846035 := by
  have q := later_sound
  exact (((((project (u:=1275) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=2433) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=92271) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2523) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2845) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=3917) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=1077) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=1480) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=2758) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=1766) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=125959) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=2967) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=1321) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=224) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=809) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=131382) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=1734) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=1783) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=2406) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=1209) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=2012) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=2310) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=4294) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=2174) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=2537) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=750) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=642) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=1889) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=3689) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=1728) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=553) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=2538) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=1599) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=2702) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=236226) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=2430) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=5624) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=3316) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=1466) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=607) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=158090) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=2849) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=23871) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414)
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545) 115341 := by
  have q := later_sound
  exact (((((project (u:=340) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=249) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=252) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=266) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=5409) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=411) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=8823) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=124) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=295) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=363) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=7670) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=415) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=10303) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=114) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=90) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=9941) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=435) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=441) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=302) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=348) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=9455) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=474) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=9218) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=225) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=164) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=384) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=95) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=65) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=247) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=5948) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=8173) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=451) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=499) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=303) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=8662) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=450) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=5595) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=422) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=693) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=134) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=14493) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=1224) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=1376) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414)
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545) 70225 := by
  have q := later_sound
  exact (((((project (u:=893) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=680) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=252) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (project (u:=1380) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check7)).append
            ((skip_packet (Blocks.order 6) (selected q check8)).append
              (project (u:=526) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=362) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=995) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=1606) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=49464) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=493) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=1049) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=553) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=255) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check18)).append
            ((project (u:=508) (Blocks.order 6) q check19 (by decide +kernel)).append
              (project (u:=788) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check21)).append
            (project (u:=684) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=589) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=563) (Blocks.order 6) q check24 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check25))))).append
        (((project (u:=885) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check27)).append
              (skip_packet (Blocks.order 6) (selected q check28)))).append
          ((project (u:=301) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=1036) (Blocks.order 6) q check30 (by decide +kernel)).append
              (project (u:=428) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check32)).append
            (project (u:=909) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((project (u:=1178) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=655) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=231) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check37)).append
            ((skip_packet (Blocks.order 6) (selected q check38)).append
              (skip_packet (Blocks.order 6) (selected q check39)))).append
          ((project (u:=1427) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((project (u:=753) (Blocks.order 6) q check41 (by decide +kernel)).append
              (project (u:=782) (Blocks.order 6) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414)
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545) 3780 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (project (u:=54) (Blocks.order 7) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((project (u:=122) (Blocks.order 7) q check12 (by decide +kernel)).append
            ((project (u:=3365) (Blocks.order 7) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((project (u:=58) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (project (u:=70) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((project (u:=55) (Blocks.order 7) q check23 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            ((skip_packet (Blocks.order 7) (selected q check27)).append
              (skip_packet (Blocks.order 7) (selected q check28)))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((skip_packet (Blocks.order 7) (selected q check30)).append
              (skip_packet (Blocks.order 7) (selected q check31)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check32)).append
            (skip_packet (Blocks.order 7) (selected q check33))).append
          ((skip_packet (Blocks.order 7) (selected q check34)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (skip_packet (Blocks.order 7) (selected q check36))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (skip_packet (Blocks.order 7) (selected q check39)))).append
          ((skip_packet (Blocks.order 7) (selected q check40)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (project (u:=56) (Blocks.order 7) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-226158004425475908838825781338761590550098959192860363049944624666405854807571126361827547610414)
      (-170778514922025076359024158800358235653645720868783125254989837231315347827961676870082924781545) 564 := by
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
            ((project (u:=336) (Blocks.order 8) q check13 (by decide +kernel)).append
              (project (u:=228) (Blocks.order 8) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17)))).append
          ((skip_packet (Blocks.order 8) (selected q check18)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (skip_packet (Blocks.order 8) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((skip_packet (Blocks.order 8) (selected q check24)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            ((skip_packet (Blocks.order 8) (selected q check27)).append
              (skip_packet (Blocks.order 8) (selected q check28)))).append
          ((skip_packet (Blocks.order 8) (selected q check29)).append
            ((skip_packet (Blocks.order 8) (selected q check30)).append
              (skip_packet (Blocks.order 8) (selected q check31)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check32)).append
            (skip_packet (Blocks.order 8) (selected q check33))).append
          ((skip_packet (Blocks.order 8) (selected q check34)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (skip_packet (Blocks.order 8) (selected q check36))))).append
        (((skip_packet (Blocks.order 8) (selected q check37)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (skip_packet (Blocks.order 8) (selected q check39)))).append
          ((skip_packet (Blocks.order 8) (selected q check40)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater42

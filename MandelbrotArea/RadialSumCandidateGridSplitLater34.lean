module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater34

/-!
# Individual orders in the later range, group 34
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater34
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040)
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744) 490093 := by
  have q := later_sound
  exact (((((project (u:=1772) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=119155) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=1675) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=1347) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1950) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=51849) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=18581) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=3255) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=962) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=4113) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=1065) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=21493) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=411) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=296) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=11000) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=112) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=835) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=8999) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=13170) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=2540) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=3353) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=1548) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=90486) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=1560) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=710) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=6740) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=170) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=4128) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=751) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=32454) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=784) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=3771) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=744) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=1043) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=1885) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=3550) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=522) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=17699) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=374) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=10863) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=20217) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=21733) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=428) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040)
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744) 658217 := by
  have q := later_sound
  exact (((((project (u:=9939) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=2669) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1142) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1911) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=5422) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=35295) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=2456) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=28863) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=9238) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=4239) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=2622) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=3299) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=1658) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=168693) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=9961) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=906) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=546) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=933) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=3708) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=1490) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=326) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=677) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=7245) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=4998) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=1357) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=9540) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=30875) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=1722) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=4215) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=543) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=1124) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=207326) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=23635) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=5797) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=10291) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=8681) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=1690) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=5622) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=27162) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=835) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=2155) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=7361) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=50) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040)
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744) 1152224 := by
  have q := later_sound
  exact (((((project (u:=2391) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=335) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=691) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check3)).append
              (project (u:=2367) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1506) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=2426) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=156) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=3149) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=422) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=419) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=34102) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=3915) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=553) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=1252) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=442) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=540) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=1025744) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=1576) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=14413) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=1403) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=2355) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=690) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=915) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=172) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=593) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=2019) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=213) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=1017) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=320) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=1034) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=214) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=5085) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=10965) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=1003) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=200) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=753) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=13845) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check38)).append
              (project (u:=12345) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=120) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=555) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=9) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040)
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744) 256936 := by
  have q := later_sound
  exact (((((project (u:=229) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=68268) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=226) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=105) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=220) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=94) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=320) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=1167) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=193) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=1477) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=764) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=573) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=334) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=2457) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=147) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=48875) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=574) (Blocks.order 6) q check16 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check17)))).append
          ((project (u:=95) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((project (u:=1387) (Blocks.order 6) q check19 (by decide +kernel)).append
              (project (u:=114) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=1637) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=92) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=144) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=105) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=1063) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=52789) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((project (u:=112) (Blocks.order 6) q check27 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check28)))).append
          ((project (u:=236) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=819) (Blocks.order 6) q check30 (by decide +kernel)).append
              (project (u:=796) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((project (u:=261) (Blocks.order 6) q check32 (by decide +kernel)).append
            (project (u:=1429) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((project (u:=126) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=668) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=116) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((project (u:=64597) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=2602) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=77) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=1546) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((project (u:=102) (Blocks.order 6) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040)
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744) 45954 := by
  have q := later_sound
  exact (((((project (u:=56) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=195) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((project (u:=5082) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=5348) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=4304) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((project (u:=156) (Blocks.order 7) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((project (u:=62) (Blocks.order 7) q check10 (by decide +kernel)).append
            (project (u:=3766) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((project (u:=164) (Blocks.order 7) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((project (u:=2229) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((project (u:=117) (Blocks.order 7) q check16 (by decide +kernel)).append
              (project (u:=4144) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((project (u:=136) (Blocks.order 7) q check19 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((project (u:=3744) (Blocks.order 7) q check21 (by decide +kernel)).append
            (project (u:=132) (Blocks.order 7) q check22 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (project (u:=90) (Blocks.order 7) q check25 (by decide +kernel))))).append
        (((project (u:=2825) (Blocks.order 7) q check26 (by decide +kernel)).append
            ((project (u:=5087) (Blocks.order 7) q check27 (by decide +kernel)).append
              (project (u:=59) (Blocks.order 7) q check28 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((project (u:=55) (Blocks.order 7) q check30 (by decide +kernel)).append
              (project (u:=55) (Blocks.order 7) q check31 (by decide +kernel)))))).append
      ((((project (u:=61) (Blocks.order 7) q check32 (by decide +kernel)).append
            (project (u:=66) (Blocks.order 7) q check33 (by decide +kernel))).append
          ((project (u:=4011) (Blocks.order 7) q check34 (by decide +kernel)).append
            ((project (u:=176) (Blocks.order 7) q check35 (by decide +kernel)).append
              (project (u:=56) (Blocks.order 7) q check36 (by decide +kernel))))).append
        (((project (u:=122) (Blocks.order 7) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (project (u:=3565) (Blocks.order 7) q check39 (by decide +kernel)))).append
          ((project (u:=91) (Blocks.order 7) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (skip_packet (Blocks.order 7) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-791020605149804788989222681809558284411213447986041349121533969798353663229931005797930777550040)
      (-768455267148440648759066534228357826867142162507787147850010364582163780094513884641959573969744) 9054 := by
  have q := later_sound
  exact (((((project (u:=333) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=458) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((project (u:=213) (Blocks.order 8) q check2 (by decide +kernel)).append
            ((project (u:=749) (Blocks.order 8) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((project (u:=323) (Blocks.order 8) q check8 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((project (u:=558) (Blocks.order 8) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((project (u:=255) (Blocks.order 8) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (project (u:=551) (Blocks.order 8) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            ((project (u:=176) (Blocks.order 8) q check16 (by decide +kernel)).append
              (project (u:=561) (Blocks.order 8) q check17 (by decide +kernel)))).append
          ((project (u:=527) (Blocks.order 8) q check18 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (project (u:=272) (Blocks.order 8) q check20 (by decide +kernel))))))).append
    (((((project (u:=205) (Blocks.order 8) q check21 (by decide +kernel)).append
            (project (u:=258) (Blocks.order 8) q check22 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((project (u:=347) (Blocks.order 8) q check24 (by decide +kernel)).append
              (project (u:=250) (Blocks.order 8) q check25 (by decide +kernel))))).append
        (((project (u:=295) (Blocks.order 8) q check26 (by decide +kernel)).append
            ((project (u:=377) (Blocks.order 8) q check27 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check28)))).append
          ((skip_packet (Blocks.order 8) (selected q check29)).append
            ((project (u:=253) (Blocks.order 8) q check30 (by decide +kernel)).append
              (project (u:=320) (Blocks.order 8) q check31 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check32)).append
            (skip_packet (Blocks.order 8) (selected q check33))).append
          ((project (u:=237) (Blocks.order 8) q check34 (by decide +kernel)).append
            ((project (u:=251) (Blocks.order 8) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check36))))).append
        (((project (u:=591) (Blocks.order 8) q check37 (by decide +kernel)).append
            ((project (u:=513) (Blocks.order 8) q check38 (by decide +kernel)).append
              (project (u:=181) (Blocks.order 8) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check40)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater34

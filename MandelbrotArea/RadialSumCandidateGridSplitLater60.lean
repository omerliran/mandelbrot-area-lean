module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater60

/-!
# Individual orders in the later range, group 60
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater60
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036 742693 := by
  have q := later_sound
  exact (((((project (u:=23234) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3314) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=1940) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=1236) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=18906) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=2412) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=12415) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=1012) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=1424) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=156872) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=582) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=3233) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=7413) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=3785) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=509) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=826) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=4731) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=2437) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=147221) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=1208) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=3260) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=138072) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=2918) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=59508) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=32310) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=4306) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=15389) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=11294) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=2267) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=1047) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=9241) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=3293) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=3416) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=3785) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=1789) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=6638) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=22044) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=7704) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=2334) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=2888) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=8926) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=1363) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=2214) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=1977) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036 292447 := by
  have q := later_sound
  exact (((((project (u:=2076) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=775) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=808) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=104795) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=439) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2083) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=4610) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=16096) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=3029) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=12796) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=5771) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=584) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=581) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=172) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=3905) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=2506) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=577) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=282) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=273) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=482) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 4) (selected q check20)).append
              (project (u:=1797) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=9785) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=900) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=301) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=631) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=21643) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=9822) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=1791) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=466) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=14309) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=1588) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=774) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=5457) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=9711) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=2256) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=1049) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=600) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=1262) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=627) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=1068) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=1917) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=41576) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=477) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036 842767 := by
  have q := later_sound
  exact (((((project (u:=1579) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=435) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1121) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1613) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=1070) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=4448) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=1113) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=547) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=685) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check9)).append
              (project (u:=968) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=1101) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=1728) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=501) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=503716) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=316) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=6756) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=918) (Blocks.order 5) q check17 (by decide +kernel)).append
              (project (u:=277162) (Blocks.order 5) q check18 (by decide +kernel)))).append
          ((project (u:=5293) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=5781) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=1207) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1045) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=850) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=216) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=79) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=122) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=2546) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=1017) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=156) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check30)).append
            ((project (u:=985) (Blocks.order 5) q check31 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check32)))))).append
      ((((project (u:=6945) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=745) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=232) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((project (u:=48) (Blocks.order 5) q check36 (by decide +kernel)).append
              (project (u:=199) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check38)).append
            ((project (u:=72) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=127) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=2612) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=3179) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=3534) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036 89886 := by
  have q := later_sound
  exact (((((project (u:=392) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=255) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=231) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=56) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=434) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=209) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=360) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=53) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=495) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=402) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=54) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=349) (Blocks.order 6) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check12))).append
          ((project (u:=432) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=406) (Blocks.order 6) q check14 (by decide +kernel)).append
              (project (u:=220) (Blocks.order 6) q check15 (by decide +kernel))))).append
        (((project (u:=487) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=60) (Blocks.order 6) q check17 (by decide +kernel)).append
              (project (u:=373) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=246) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=135) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=31304) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=693) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=92) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=26908) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=20644) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=704) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check27)).append
            ((skip_packet (Blocks.order 6) (selected q check28)).append
              (project (u:=94) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=113) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=439) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=75) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=402) (Blocks.order 6) q check33 (by decide +kernel)).append
            (project (u:=102) (Blocks.order 6) q check34 (by decide +kernel))).append
          ((project (u:=88) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((project (u:=261) (Blocks.order 6) q check36 (by decide +kernel)).append
              (project (u:=419) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((project (u:=251) (Blocks.order 6) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check39)).append
              (skip_packet (Blocks.order 6) (selected q check40)))).append
          ((project (u:=310) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=1117) (Blocks.order 6) q check42 (by decide +kernel)).append
              (project (u:=221) (Blocks.order 6) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036 17347 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (project (u:=1787) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((project (u:=3254) (Blocks.order 7) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=109) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((project (u:=1841) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check14)).append
              (project (u:=1863) (Blocks.order 7) q check15 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((project (u:=915) (Blocks.order 7) q check17 (by decide +kernel)).append
              (project (u:=1004) (Blocks.order 7) q check18 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check19)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (project (u:=1477) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (project (u:=1722) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((project (u:=3176) (Blocks.order 7) q check27 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (skip_packet (Blocks.order 7) (selected q check34))).append
          ((skip_packet (Blocks.order 7) (selected q check35)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (project (u:=132) (Blocks.order 7) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check38)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (skip_packet (Blocks.order 7) (selected q check40)))).append
          ((skip_packet (Blocks.order 7) (selected q check41)).append
            ((project (u:=43) (Blocks.order 7) q check42 (by decide +kernel)).append
              (project (u:=24) (Blocks.order 7) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036 3132 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (project (u:=250) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=64) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((project (u:=127) (Blocks.order 8) q check6 (by decide +kernel)).append
              (project (u:=283) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (project (u:=240) (Blocks.order 8) q check10 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (project (u:=110) (Blocks.order 8) q check12 (by decide +kernel))).append
          ((project (u:=101) (Blocks.order 8) q check13 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (project (u:=204) (Blocks.order 8) q check15 (by decide +kernel))))).append
        (((project (u:=83) (Blocks.order 8) q check16 (by decide +kernel)).append
            ((project (u:=196) (Blocks.order 8) q check17 (by decide +kernel)).append
              (project (u:=52) (Blocks.order 8) q check18 (by decide +kernel)))).append
          ((project (u:=149) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((project (u:=86) (Blocks.order 8) q check20 (by decide +kernel)).append
              (project (u:=207) (Blocks.order 8) q check21 (by decide +kernel))))))).append
    (((((project (u:=175) (Blocks.order 8) q check22 (by decide +kernel)).append
            (project (u:=68) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((project (u:=270) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((project (u:=68) (Blocks.order 8) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((project (u:=82) (Blocks.order 8) q check27 (by decide +kernel)).append
            ((project (u:=244) (Blocks.order 8) q check28 (by decide +kernel)).append
              (project (u:=73) (Blocks.order 8) q check29 (by decide +kernel)))).append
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
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater60

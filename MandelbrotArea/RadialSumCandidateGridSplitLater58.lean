module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater58

/-!
# Individual orders in the later range, group 58
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater58
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474 2508995 := by
  have q := later_sound
  exact (((((project (u:=4235) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=11918) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=1357847) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=23425) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=5517) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=35602) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=4446) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=9996) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=2025) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=3345) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=5029) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=3931) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=3391) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=2562) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=102840) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=3767) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=5593) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=5719) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=15249) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=4861) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=51265) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=8590) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=10899) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=6331) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=6065) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=12261) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=5116) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=18505) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=21967) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=2917) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=153873) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=11401) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=3762) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=1762) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=366686) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=6404) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=3421) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=79678) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=3795) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=43740) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=15382) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=60968) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=2909) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474 311952 := by
  have q := later_sound
  exact (((((project (u:=1699) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1183) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1700) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=2526) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3972) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1645) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=643) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=117366) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=4058) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=760) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=773) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=6716) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=3869) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=848) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=952) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=6794) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=3904) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=126) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=1514) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=22796) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=3248) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=3319) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=10152) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=135) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=5383) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=1410) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=1111) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=1885) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=10697) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=3807) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=1217) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=929) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=34588) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=19388) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=836) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=1125) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=1280) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=6130) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=716) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=1684) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=12664) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=2208) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=4196) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474 167289 := by
  have q := later_sound
  exact (((((project (u:=134) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=5857) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=145) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=4548) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=442) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=322) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=262) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=1826) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=208) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=8239) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=100) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=720) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=962) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check13)).append
              (project (u:=1059) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=288) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=1955) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=97) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=1570) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=279) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=581) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=195) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=3398) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=1061) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=110724) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=1152) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=26) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=102) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=698) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=369) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=919) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=1818) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=2390) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=2608) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=4977) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=31) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=2196) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=2170) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=449) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=239) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=823) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=1150) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=200) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474 64832 := by
  have q := later_sound
  exact (((((project (u:=291) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=557) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=250) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=497) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (project (u:=380) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=896) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=516) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=422) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check10)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((project (u:=85) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check13)).append
              (skip_packet (Blocks.order 6) (selected q check14))))).append
        (((project (u:=88) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=24087) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=8241) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((project (u:=125) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((project (u:=217) (Blocks.order 6) q check19 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check20))))))).append
    (((((project (u:=111) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=157) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=5797) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=78) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=166) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=10145) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((project (u:=18) (Blocks.order 6) q check27 (by decide +kernel)).append
              (project (u:=116) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check29)).append
            ((skip_packet (Blocks.order 6) (selected q check30)).append
              (project (u:=195) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((project (u:=347) (Blocks.order 6) q check32 (by decide +kernel)).append
            (project (u:=636) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((project (u:=484) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=105) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=210) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((project (u:=106) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=104) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=9331) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check40)).append
            ((project (u:=74) (Blocks.order 6) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474 8958 := by
  have q := later_sound
  exact (((((project (u:=575) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((project (u:=23) (Blocks.order 7) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            ((project (u:=497) (Blocks.order 7) q check16 (by decide +kernel)).append
              (project (u:=2245) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (project (u:=1137) (Blocks.order 7) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((project (u:=602) (Blocks.order 7) q check23 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (project (u:=511) (Blocks.order 7) q check25 (by decide +kernel))))).append
        (((project (u:=550) (Blocks.order 7) q check26 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check27)).append
              (skip_packet (Blocks.order 7) (selected q check28)))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((skip_packet (Blocks.order 7) (selected q check30)).append
              (project (u:=561) (Blocks.order 7) q check31 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check32)).append
            (skip_packet (Blocks.order 7) (selected q check33))).append
          ((skip_packet (Blocks.order 7) (selected q check34)).append
            ((project (u:=850) (Blocks.order 7) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check36))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((project (u:=720) (Blocks.order 7) q check38 (by decide +kernel)).append
              (project (u:=687) (Blocks.order 7) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check40)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (skip_packet (Blocks.order 7) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      738675070238247936736831593071063309243777261462199723637561938597484855598537293175081718237723
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474 1031 := by
  have q := later_sound
  exact (((((project (u:=48) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=100) (Blocks.order 8) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            ((project (u:=112) (Blocks.order 8) q check16 (by decide +kernel)).append
              (project (u:=178) (Blocks.order 8) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check18)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (project (u:=47) (Blocks.order 8) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((project (u:=47) (Blocks.order 8) q check23 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check24)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            ((project (u:=91) (Blocks.order 8) q check27 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check28)))).append
          ((project (u:=84) (Blocks.order 8) q check29 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check30)).append
              (project (u:=98) (Blocks.order 8) q check31 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check32)).append
            (skip_packet (Blocks.order 8) (selected q check33))).append
          ((skip_packet (Blocks.order 8) (selected q check34)).append
            ((project (u:=72) (Blocks.order 8) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check36))))).append
        (((skip_packet (Blocks.order 8) (selected q check37)).append
            ((project (u:=58) (Blocks.order 8) q check38 (by decide +kernel)).append
              (project (u:=39) (Blocks.order 8) q check39 (by decide +kernel)))).append
          ((project (u:=57) (Blocks.order 8) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater58

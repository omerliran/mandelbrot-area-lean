module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater28

/-!
# Individual orders in the later range, group 28
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater28
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751)
      (-1215565728558919448212790712649960578146047590349174100339148873540807365133678858954017503416233) 5706195 := by
  have q := later_sound
  exact (((((project (u:=1886) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=96039) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=3063) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=2587) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=5209) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=1553) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=101955) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=16932) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=6166) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=21929) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=32712) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=7750) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=12605) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=456961) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=2173) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=4893) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=15720) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=47057) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=21506) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=9859) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=12627) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=4724) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=7432) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=5978) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=3294) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=3445) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=17505) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=22812) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=1826) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=1274) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=65060) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=42807) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=3520) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=1700) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=7877) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=2946) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=8770) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=3895) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=4912) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=12451) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=4536421) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=8290) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=58074) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751)
      (-1215565728558919448212790712649960578146047590349174100339148873540807365133678858954017503416233) 446077 := by
  have q := later_sound
  exact (((((project (u:=5403) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=5142) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=351) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=8920) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=6579) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=812) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=5610) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=942) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=3793) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=3797) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=2421) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=40402) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=415) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=4937) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=1217) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=5489) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=2178) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=2729) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=2028) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=5811) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=1615) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=2006) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=824) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=1122) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=490) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=3001) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=2385) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=6932) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=3330) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=4704) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=2395) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=951) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=277882) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=6683) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=566) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=523) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=8677) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=2678) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=7577) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=619) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=607) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=1325) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=209) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751)
      (-1215565728558919448212790712649960578146047590349174100339148873540807365133678858954017503416233) 119737 := by
  have q := later_sound
  exact (((((project (u:=1209) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=709) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=923) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=1070) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=876) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=479) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=760) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=13423) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=610) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=510) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=2768) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=87) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=8138) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=440) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=16652) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=495) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=10135) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=606) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=558) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=300) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=174) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=318) (Blocks.order 5) q check21 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check22))).append
          ((skip_packet (Blocks.order 5) (selected q check23)).append
            ((project (u:=168) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=915) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check26)).append
            ((project (u:=1264) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=2536) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=13637) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=270) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=656) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=479) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=17474) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=552) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check35)).append
              (project (u:=18421) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=314) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=793) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=148) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 5) (selected q check40)).append
            ((project (u:=242) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=628) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751)
      (-1215565728558919448212790712649960578146047590349174100339148873540807365133678858954017503416233) 95155 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=96) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((project (u:=942) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check8)).append
              (skip_packet (Blocks.order 6) (selected q check9)))))).append
      ((((project (u:=248) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=1497) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=70) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=1316) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=970) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=1053) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=1844) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=16) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check18)).append
            ((skip_packet (Blocks.order 6) (selected q check19)).append
              (skip_packet (Blocks.order 6) (selected q check20))))))).append
    (((((project (u:=1289) (Blocks.order 6) q check21 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check22))).append
          ((skip_packet (Blocks.order 6) (selected q check23)).append
            ((project (u:=74512) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=69) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check26)).append
            ((project (u:=99) (Blocks.order 6) q check27 (by decide +kernel)).append
              (project (u:=134) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((project (u:=1743) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=1348) (Blocks.order 6) q check30 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check31)))))).append
      ((((project (u:=32) (Blocks.order 6) q check32 (by decide +kernel)).append
            (project (u:=1952) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check34)).append
            ((project (u:=1326) (Blocks.order 6) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check36))))).append
        (((skip_packet (Blocks.order 6) (selected q check37)).append
            ((skip_packet (Blocks.order 6) (selected q check38)).append
              (project (u:=1201) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=3398) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check41)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751)
      (-1215565728558919448212790712649960578146047590349174100339148873540807365133678858954017503416233) 10725 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((project (u:=114) (Blocks.order 7) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (project (u:=133) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((project (u:=68) (Blocks.order 7) q check12 (by decide +kernel)).append
            ((project (u:=182) (Blocks.order 7) q check13 (by decide +kernel)).append
              (project (u:=84) (Blocks.order 7) q check14 (by decide +kernel))))).append
        (((project (u:=265) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((project (u:=221) (Blocks.order 7) q check16 (by decide +kernel)).append
              (project (u:=201) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((project (u:=344) (Blocks.order 7) q check21 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((project (u:=91) (Blocks.order 7) q check23 (by decide +kernel)).append
            ((project (u:=7283) (Blocks.order 7) q check24 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            ((skip_packet (Blocks.order 7) (selected q check27)).append
              (skip_packet (Blocks.order 7) (selected q check28)))).append
          ((project (u:=124) (Blocks.order 7) q check29 (by decide +kernel)).append
            ((project (u:=101) (Blocks.order 7) q check30 (by decide +kernel)).append
              (project (u:=93) (Blocks.order 7) q check31 (by decide +kernel)))))).append
      ((((project (u:=227) (Blocks.order 7) q check32 (by decide +kernel)).append
            (project (u:=74) (Blocks.order 7) q check33 (by decide +kernel))).append
          ((project (u:=181) (Blocks.order 7) q check34 (by decide +kernel)).append
            ((project (u:=77) (Blocks.order 7) q check35 (by decide +kernel)).append
              (project (u:=125) (Blocks.order 7) q check36 (by decide +kernel))))).append
        (((project (u:=172) (Blocks.order 7) q check37 (by decide +kernel)).append
            ((project (u:=135) (Blocks.order 7) q check38 (by decide +kernel)).append
              (project (u:=110) (Blocks.order 7) q check39 (by decide +kernel)))).append
          ((project (u:=244) (Blocks.order 7) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (project (u:=76) (Blocks.order 7) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751)
      (-1215565728558919448212790712649960578146047590349174100339148873540807365133678858954017503416233) 1275 := by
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
              (project (u:=288) (Blocks.order 8) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17)))).append
          ((skip_packet (Blocks.order 8) (selected q check18)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (skip_packet (Blocks.order 8) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((project (u:=987) (Blocks.order 8) q check24 (by decide +kernel)).append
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
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater28

module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater18

/-!
# Individual orders in the later range, group 18
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater18
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412)
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212) 1572752 := by
  have q := later_sound
  exact (((((project (u:=3702) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=167034) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=4495) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=2299) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=14993) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=6992) (Blocks.order 3) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 3) (selected q check6))).append
          ((project (u:=3246) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=6277) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=7196) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=6302) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=26357) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=441730) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=3343) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=12850) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=11026) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=1526) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=7248) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=2091) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=8656) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=8018) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=3213) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=102475) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=2362) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=2645) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=4088) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=46177) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=2236) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=12346) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=283777) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=1528) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=3875) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=6822) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=19432) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=1775) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=295188) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=4433) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=9488) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=11013) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=8944) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=5256) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=278) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=20) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412)
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212) 516112 := by
  have q := later_sound
  exact (((((project (u:=8427) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=10814) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=499) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=6998) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=3634) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=930) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=232433) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=3165) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=1023) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=25811) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=246) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=2291) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=719) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=27342) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=2267) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=1357) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=1675) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=713) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=29665) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=1147) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=402) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=13492) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=448) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=27235) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=647) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=23498) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=3564) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=570) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=1349) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=1646) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=13517) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=19508) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=1489) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=1467) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=24282) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=679) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=441) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=16746) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=1654) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=1420) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=884) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 4) (selected q check41)).append
              (project (u:=18) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412)
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212) 1242327 := by
  have q := later_sound
  exact (((((project (u:=827) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1744) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1055) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=2918) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=549) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=76) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=20118) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=1518) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=1752) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=50) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=3123) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=1469) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=2047) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=1493) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=184) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check15)).append
            ((project (u:=3629) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=157) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=2684) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=43) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=3437) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=1630) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=344) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=2883) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=451) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=1483) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=1922) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=1428) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=1037) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=1664) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=3202) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=2436) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 5) (selected q check32)).append
            (skip_packet (Blocks.order 5) (selected q check33))).append
          ((project (u:=1881) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=2632) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=2806) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=771) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check38)).append
              (project (u:=104) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=3324) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=1162443) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=1013) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412)
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212) 116133 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=251) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=981) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=1210) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=1003) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=181) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=283) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=551) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=69) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=563) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=331) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=263) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            ((project (u:=258) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=215) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((project (u:=454) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((project (u:=919) (Blocks.order 6) q check19 (by decide +kernel)).append
              (project (u:=305) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=172) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=359) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=161) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=88) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=319) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=196) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((project (u:=536) (Blocks.order 6) q check27 (by decide +kernel)).append
              (project (u:=131) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((project (u:=368) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=332) (Blocks.order 6) q check30 (by decide +kernel)).append
              (project (u:=266) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((project (u:=247) (Blocks.order 6) q check32 (by decide +kernel)).append
            (project (u:=644) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((project (u:=274) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=279) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=271) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((project (u:=273) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=145) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=18) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=843) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((project (u:=1713) (Blocks.order 6) q check41 (by decide +kernel)).append
              (project (u:=100661) (Blocks.order 6) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412)
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212) 14796 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=59) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (project (u:=149) (Blocks.order 7) q check6 (by decide +kernel))).append
          ((project (u:=63) (Blocks.order 7) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (project (u:=4223) (Blocks.order 7) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (skip_packet (Blocks.order 7) (selected q check17)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (skip_packet (Blocks.order 7) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check21)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((skip_packet (Blocks.order 7) (selected q check24)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            ((skip_packet (Blocks.order 7) (selected q check27)).append
              (skip_packet (Blocks.order 7) (selected q check28)))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((skip_packet (Blocks.order 7) (selected q check30)).append
              (project (u:=60) (Blocks.order 7) q check31 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check32)).append
            (project (u:=25) (Blocks.order 7) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check34)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (skip_packet (Blocks.order 7) (selected q check36))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((project (u:=36) (Blocks.order 7) q check38 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check39)))).append
          ((project (u:=4071) (Blocks.order 7) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (project (u:=6110) (Blocks.order 7) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2019875642221840236229780612362452467440368634826070535232321376766352543828120864683337319362412)
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212) 2579 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=281) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (project (u:=317) (Blocks.order 8) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check15)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17)))).append
          ((skip_packet (Blocks.order 8) (selected q check18)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (skip_packet (Blocks.order 8) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((project (u:=297) (Blocks.order 8) q check24 (by decide +kernel)).append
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
          ((project (u:=441) (Blocks.order 8) q check40 (by decide +kernel)).append
            ((project (u:=359) (Blocks.order 8) q check41 (by decide +kernel)).append
              (project (u:=884) (Blocks.order 8) q check42 (by decide +kernel)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater18

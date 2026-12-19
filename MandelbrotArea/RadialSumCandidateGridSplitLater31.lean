module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater31

/-!
# Individual orders in the later range, group 31
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater31
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900)
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343) 1383960 := by
  have q := later_sound
  exact (((((project (u:=9514) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=6418) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=1373) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=606) (Blocks.order 3) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) (selected q check4))))).append
        (((project (u:=108) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=955) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=740) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=226) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=7264) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=346806) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=9019) (Blocks.order 3) q check11 (by decide +kernel)).append
            ((project (u:=1979) (Blocks.order 3) q check12 (by decide +kernel)).append
              (project (u:=9029) (Blocks.order 3) q check13 (by decide +kernel)))).append
          ((project (u:=4734) (Blocks.order 3) q check14 (by decide +kernel)).append
            ((project (u:=6054) (Blocks.order 3) q check15 (by decide +kernel)).append
              (project (u:=12144) (Blocks.order 3) q check16 (by decide +kernel))))).append
        (((project (u:=5370) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=436774) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=1535) (Blocks.order 3) q check19 (by decide +kernel)))).append
          ((project (u:=7479) (Blocks.order 3) q check20 (by decide +kernel)).append
            ((project (u:=39226) (Blocks.order 3) q check21 (by decide +kernel)).append
              (project (u:=3875) (Blocks.order 3) q check22 (by decide +kernel))))))).append
    (((((project (u:=14365) (Blocks.order 3) q check23 (by decide +kernel)).append
            (project (u:=1213) (Blocks.order 3) q check24 (by decide +kernel))).append
          ((project (u:=8039) (Blocks.order 3) q check25 (by decide +kernel)).append
            ((project (u:=6297) (Blocks.order 3) q check26 (by decide +kernel)).append
              (project (u:=3934) (Blocks.order 3) q check27 (by decide +kernel))))).append
        (((project (u:=10394) (Blocks.order 3) q check28 (by decide +kernel)).append
            ((project (u:=24791) (Blocks.order 3) q check29 (by decide +kernel)).append
              (project (u:=9207) (Blocks.order 3) q check30 (by decide +kernel)))).append
          ((project (u:=2339) (Blocks.order 3) q check31 (by decide +kernel)).append
            ((project (u:=8009) (Blocks.order 3) q check32 (by decide +kernel)).append
              (project (u:=8298) (Blocks.order 3) q check33 (by decide +kernel)))))).append
      ((((project (u:=565) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=1921) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=25329) (Blocks.order 3) q check36 (by decide +kernel)))).append
          ((project (u:=12373) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=2038) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=5128) (Blocks.order 3) q check39 (by decide +kernel))))).append
        (((project (u:=3844) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=301439) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=17078) (Blocks.order 3) q check42 (by decide +kernel)))).append
          ((project (u:=3709) (Blocks.order 3) q check43 (by decide +kernel)).append
            ((project (u:=2003) (Blocks.order 3) q check44 (by decide +kernel)).append
              (project (u:=419) (Blocks.order 3) q check45 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900)
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343) 288345 := by
  have q := later_sound
  exact (((((project (u:=722) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=771) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=331) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=29477) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=394) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 4) (selected q check5)).append
            ((project (u:=133) (Blocks.order 4) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) (selected q check7)))).append
          ((project (u:=153) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=595) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=20007) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=803) (Blocks.order 4) q check11 (by decide +kernel)).append
            ((project (u:=318) (Blocks.order 4) q check12 (by decide +kernel)).append
              (project (u:=1578) (Blocks.order 4) q check13 (by decide +kernel)))).append
          ((project (u:=608) (Blocks.order 4) q check14 (by decide +kernel)).append
            ((project (u:=730) (Blocks.order 4) q check15 (by decide +kernel)).append
              (project (u:=2033) (Blocks.order 4) q check16 (by decide +kernel))))).append
        (((project (u:=1468) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=1385) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=33800) (Blocks.order 4) q check19 (by decide +kernel)))).append
          ((project (u:=597) (Blocks.order 4) q check20 (by decide +kernel)).append
            ((project (u:=25132) (Blocks.order 4) q check21 (by decide +kernel)).append
              (project (u:=496) (Blocks.order 4) q check22 (by decide +kernel))))))).append
    (((((project (u:=1516) (Blocks.order 4) q check23 (by decide +kernel)).append
            (project (u:=7386) (Blocks.order 4) q check24 (by decide +kernel))).append
          ((project (u:=575) (Blocks.order 4) q check25 (by decide +kernel)).append
            ((project (u:=1368) (Blocks.order 4) q check26 (by decide +kernel)).append
              (project (u:=29064) (Blocks.order 4) q check27 (by decide +kernel))))).append
        (((project (u:=2284) (Blocks.order 4) q check28 (by decide +kernel)).append
            ((project (u:=2719) (Blocks.order 4) q check29 (by decide +kernel)).append
              (project (u:=1398) (Blocks.order 4) q check30 (by decide +kernel)))).append
          ((project (u:=792) (Blocks.order 4) q check31 (by decide +kernel)).append
            ((project (u:=1005) (Blocks.order 4) q check32 (by decide +kernel)).append
              (project (u:=602) (Blocks.order 4) q check33 (by decide +kernel)))))).append
      ((((project (u:=27095) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=23537) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=974) (Blocks.order 4) q check36 (by decide +kernel)))).append
          ((project (u:=1883) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=17544) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=705) (Blocks.order 4) q check39 (by decide +kernel))))).append
        (((project (u:=739) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=348) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=1147) (Blocks.order 4) q check42 (by decide +kernel)))).append
          ((project (u:=15987) (Blocks.order 4) q check43 (by decide +kernel)).append
            ((project (u:=28073) (Blocks.order 4) q check44 (by decide +kernel)).append
              (project (u:=73) (Blocks.order 4) q check45 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900)
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343) 1130913 := by
  have q := later_sound
  exact (((((project (u:=1803) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=86) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check2)).append
            ((project (u:=2866) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=20946) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=1247) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((project (u:=2980) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=1055121) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=2502) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=1666) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=1010) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=991) (Blocks.order 5) q check11 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check12)).append
              (project (u:=1797) (Blocks.order 5) q check13 (by decide +kernel)))).append
          ((project (u:=17) (Blocks.order 5) q check14 (by decide +kernel)).append
            ((project (u:=1699) (Blocks.order 5) q check15 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check16))))).append
        (((project (u:=1700) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=119) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=1913) (Blocks.order 5) q check19 (by decide +kernel)))).append
          ((project (u:=1452) (Blocks.order 5) q check20 (by decide +kernel)).append
            ((project (u:=1755) (Blocks.order 5) q check21 (by decide +kernel)).append
              (project (u:=16) (Blocks.order 5) q check22 (by decide +kernel))))))).append
    (((((project (u:=2118) (Blocks.order 5) q check23 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check24))).append
          ((project (u:=1393) (Blocks.order 5) q check25 (by decide +kernel)).append
            ((project (u:=616) (Blocks.order 5) q check26 (by decide +kernel)).append
              (project (u:=2312) (Blocks.order 5) q check27 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check28)).append
            ((project (u:=406) (Blocks.order 5) q check29 (by decide +kernel)).append
              (project (u:=240) (Blocks.order 5) q check30 (by decide +kernel)))).append
          ((project (u:=1799) (Blocks.order 5) q check31 (by decide +kernel)).append
            ((project (u:=1410) (Blocks.order 5) q check32 (by decide +kernel)).append
              (project (u:=1614) (Blocks.order 5) q check33 (by decide +kernel)))))).append
      ((((project (u:=1459) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=2549) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=225) (Blocks.order 5) q check36 (by decide +kernel)))).append
          ((project (u:=1757) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=873) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=2256) (Blocks.order 5) q check39 (by decide +kernel))))).append
        (((project (u:=2445) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=1694) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=1046) (Blocks.order 5) q check42 (by decide +kernel)))).append
          ((project (u:=697) (Blocks.order 5) q check43 (by decide +kernel)).append
            ((project (u:=2318) (Blocks.order 5) q check44 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check45)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900)
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343) 103105 := by
  have q := later_sound
  exact (((((project (u:=282) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=1319) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=1945) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=86990) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((project (u:=1948) (Blocks.order 6) q check6 (by decide +kernel)).append
              (project (u:=808) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((project (u:=945) (Blocks.order 6) q check8 (by decide +kernel)).append
            ((project (u:=202) (Blocks.order 6) q check9 (by decide +kernel)).append
              (project (u:=334) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=169) (Blocks.order 6) q check11 (by decide +kernel)).append
            ((project (u:=128) (Blocks.order 6) q check12 (by decide +kernel)).append
              (project (u:=147) (Blocks.order 6) q check13 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check14)).append
            ((project (u:=150) (Blocks.order 6) q check15 (by decide +kernel)).append
              (project (u:=119) (Blocks.order 6) q check16 (by decide +kernel))))).append
        (((project (u:=196) (Blocks.order 6) q check17 (by decide +kernel)).append
            ((project (u:=357) (Blocks.order 6) q check18 (by decide +kernel)).append
              (project (u:=294) (Blocks.order 6) q check19 (by decide +kernel)))).append
          ((project (u:=311) (Blocks.order 6) q check20 (by decide +kernel)).append
            ((project (u:=357) (Blocks.order 6) q check21 (by decide +kernel)).append
              (project (u:=106) (Blocks.order 6) q check22 (by decide +kernel))))))).append
    (((((project (u:=126) (Blocks.order 6) q check23 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check24))).append
          ((project (u:=186) (Blocks.order 6) q check25 (by decide +kernel)).append
            ((project (u:=839) (Blocks.order 6) q check26 (by decide +kernel)).append
              (project (u:=373) (Blocks.order 6) q check27 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check28)).append
            ((skip_packet (Blocks.order 6) (selected q check29)).append
              (project (u:=206) (Blocks.order 6) q check30 (by decide +kernel)))).append
          ((project (u:=162) (Blocks.order 6) q check31 (by decide +kernel)).append
            ((project (u:=200) (Blocks.order 6) q check32 (by decide +kernel)).append
              (project (u:=293) (Blocks.order 6) q check33 (by decide +kernel)))))).append
      ((((project (u:=545) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=240) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=318) (Blocks.order 6) q check36 (by decide +kernel)))).append
          ((project (u:=231) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=125) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=352) (Blocks.order 6) q check39 (by decide +kernel))))).append
        (((project (u:=329) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((project (u:=221) (Blocks.order 6) q check41 (by decide +kernel)).append
              (project (u:=315) (Blocks.order 6) q check42 (by decide +kernel)))).append
          ((project (u:=212) (Blocks.order 6) q check43 (by decide +kernel)).append
            ((project (u:=514) (Blocks.order 6) q check44 (by decide +kernel)).append
              (project (u:=211) (Blocks.order 6) q check45 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900)
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343) 17753 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((project (u:=204) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=136) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((project (u:=10283) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((project (u:=120) (Blocks.order 7) q check6 (by decide +kernel)).append
              (project (u:=53) (Blocks.order 7) q check7 (by decide +kernel)))).append
          ((project (u:=3256) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            ((skip_packet (Blocks.order 7) (selected q check12)).append
              (skip_packet (Blocks.order 7) (selected q check13)))).append
          ((skip_packet (Blocks.order 7) (selected q check14)).append
            ((skip_packet (Blocks.order 7) (selected q check15)).append
              (skip_packet (Blocks.order 7) (selected q check16))))).append
        (((project (u:=54) (Blocks.order 7) q check17 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check18)).append
              (skip_packet (Blocks.order 7) (selected q check19)))).append
          ((skip_packet (Blocks.order 7) (selected q check20)).append
            ((skip_packet (Blocks.order 7) (selected q check21)).append
              (skip_packet (Blocks.order 7) (selected q check22))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check23)).append
            (skip_packet (Blocks.order 7) (selected q check24))).append
          ((skip_packet (Blocks.order 7) (selected q check25)).append
            ((skip_packet (Blocks.order 7) (selected q check26)).append
              (skip_packet (Blocks.order 7) (selected q check27))))).append
        (((skip_packet (Blocks.order 7) (selected q check28)).append
            ((skip_packet (Blocks.order 7) (selected q check29)).append
              (skip_packet (Blocks.order 7) (selected q check30)))).append
          ((skip_packet (Blocks.order 7) (selected q check31)).append
            ((project (u:=3647) (Blocks.order 7) q check32 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check33)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check34)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (skip_packet (Blocks.order 7) (selected q check36)))).append
          ((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (skip_packet (Blocks.order 7) (selected q check39))))).append
        (((skip_packet (Blocks.order 7) (selected q check40)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (skip_packet (Blocks.order 7) (selected q check42)))).append
          ((skip_packet (Blocks.order 7) (selected q check43)).append
            ((skip_packet (Blocks.order 7) (selected q check44)).append
              (skip_packet (Blocks.order 7) (selected q check45)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1108487637516296063358531500185846693858977040694278575681816367249157663457929112369815390401900)
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343) 2918 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=731) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((project (u:=501) (Blocks.order 8) q check5 (by decide +kernel)).append
            ((project (u:=524) (Blocks.order 8) q check6 (by decide +kernel)).append
              (project (u:=286) (Blocks.order 8) q check7 (by decide +kernel)))).append
          ((project (u:=353) (Blocks.order 8) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            ((skip_packet (Blocks.order 8) (selected q check12)).append
              (skip_packet (Blocks.order 8) (selected q check13)))).append
          ((skip_packet (Blocks.order 8) (selected q check14)).append
            ((skip_packet (Blocks.order 8) (selected q check15)).append
              (skip_packet (Blocks.order 8) (selected q check16))))).append
        (((skip_packet (Blocks.order 8) (selected q check17)).append
            ((skip_packet (Blocks.order 8) (selected q check18)).append
              (skip_packet (Blocks.order 8) (selected q check19)))).append
          ((skip_packet (Blocks.order 8) (selected q check20)).append
            ((skip_packet (Blocks.order 8) (selected q check21)).append
              (project (u:=268) (Blocks.order 8) q check22 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check23)).append
            (skip_packet (Blocks.order 8) (selected q check24))).append
          ((skip_packet (Blocks.order 8) (selected q check25)).append
            ((skip_packet (Blocks.order 8) (selected q check26)).append
              (skip_packet (Blocks.order 8) (selected q check27))))).append
        (((skip_packet (Blocks.order 8) (selected q check28)).append
            ((skip_packet (Blocks.order 8) (selected q check29)).append
              (skip_packet (Blocks.order 8) (selected q check30)))).append
          ((skip_packet (Blocks.order 8) (selected q check31)).append
            ((project (u:=255) (Blocks.order 8) q check32 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check33)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check34)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (skip_packet (Blocks.order 8) (selected q check36)))).append
          ((skip_packet (Blocks.order 8) (selected q check37)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (skip_packet (Blocks.order 8) (selected q check39))))).append
        (((skip_packet (Blocks.order 8) (selected q check40)).append
            ((skip_packet (Blocks.order 8) (selected q check41)).append
              (skip_packet (Blocks.order 8) (selected q check42)))).append
          ((skip_packet (Blocks.order 8) (selected q check43)).append
            ((skip_packet (Blocks.order 8) (selected q check44)).append
              (skip_packet (Blocks.order 8) (selected q check45)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater31

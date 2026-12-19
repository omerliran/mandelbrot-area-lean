module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater59

/-!
# Individual orders in the later range, group 59
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater59
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181 1091930 := by
  have q := later_sound
  exact (((((project (u:=2525) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=4546) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=21101) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=1898) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=9233) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=9412) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=4991) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=47114) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=8794) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=5821) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=1417) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=1959) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=2573) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=2987) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=8292) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=4875) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=13809) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=602929) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=4441) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=28948) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=14119) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=81089) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=3606) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=8859) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=1728) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=2427) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=6561) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=432) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=478) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=4445) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=118141) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=19317) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=1882) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=1726) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=16530) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=846) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=2459) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=6463) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=2449) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=1635) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=1549) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=6621) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=903) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181 353374 := by
  have q := later_sound
  exact (((((project (u:=835) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=720) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1815) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=97) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1566) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2738) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=565) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=1994) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=13526) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=1979) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=4792) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=768) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=13151) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=1579) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=1429) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=2705) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=26855) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=1629) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=1521) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=1852) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=2288) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=1325) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=4286) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=44217) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=3179) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=1257) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=2111) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=2544) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=36834) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=6931) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=1228) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=1570) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=3098) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=2675) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=13451) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=46991) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=824) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=8893) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=5693) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=1435) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=1148) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=74757) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=4523) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181 391495 := by
  have q := later_sound
  exact (((((project (u:=238) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=4046) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=189108) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=923) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=2770) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=446) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=880) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=346) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=108) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=3168) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=658) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=1222) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check12)).append
            ((project (u:=303) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=2841) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=318) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=1436) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=46) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=87) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=2835) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=104) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=2653) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=2826) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=518) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=1861) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=271) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=492) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=135893) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=2589) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=6161) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=1188) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=699) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=514) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=4724) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=1294) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=3935) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=3780) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=659) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=1292) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=3181) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=936) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=3969) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=177) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181 113336 := by
  have q := later_sound
  exact (((((project (u:=62) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=372) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=10727) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=293) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=193) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (project (u:=190) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=185) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check8)).append
              (project (u:=516) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=52) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=8437) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=127) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=223) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=152) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=85) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=221) (Blocks.order 6) q check16 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check17)))).append
          ((project (u:=13104) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((project (u:=544) (Blocks.order 6) q check19 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check20))))))).append
    (((((project (u:=116) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=143) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=13275) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((project (u:=331) (Blocks.order 6) q check24 (by decide +kernel)).append
              (project (u:=10640) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=22) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((project (u:=432) (Blocks.order 6) q check27 (by decide +kernel)).append
              (project (u:=6436) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((project (u:=293) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=853) (Blocks.order 6) q check30 (by decide +kernel)).append
              (project (u:=220) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((project (u:=470) (Blocks.order 6) q check32 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check33))).append
          ((project (u:=207) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=395) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=20480) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((project (u:=276) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=225) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=407) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=21405) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((project (u:=485) (Blocks.order 6) q check41 (by decide +kernel)).append
              (project (u:=742) (Blocks.order 6) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181 18251 := by
  have q := later_sound
  exact (((((project (u:=1580) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=544) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((project (u:=1180) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=893) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (project (u:=539) (Blocks.order 7) q check9 (by decide +kernel)))))).append
      ((((project (u:=880) (Blocks.order 7) q check10 (by decide +kernel)).append
            (project (u:=450) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (project (u:=1413) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((skip_packet (Blocks.order 7) (selected q check19)).append
              (project (u:=998) (Blocks.order 7) q check20 (by decide +kernel))))))).append
    (((((project (u:=635) (Blocks.order 7) q check21 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((project (u:=996) (Blocks.order 7) q check24 (by decide +kernel)).append
              (project (u:=564) (Blocks.order 7) q check25 (by decide +kernel))))).append
        (((project (u:=484) (Blocks.order 7) q check26 (by decide +kernel)).append
            ((project (u:=727) (Blocks.order 7) q check27 (by decide +kernel)).append
              (project (u:=497) (Blocks.order 7) q check28 (by decide +kernel)))).append
          ((project (u:=350) (Blocks.order 7) q check29 (by decide +kernel)).append
            ((project (u:=46) (Blocks.order 7) q check30 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check31)))))).append
      ((((project (u:=1120) (Blocks.order 7) q check32 (by decide +kernel)).append
            (project (u:=1138) (Blocks.order 7) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check34)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (project (u:=1053) (Blocks.order 7) q check36 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (project (u:=945) (Blocks.order 7) q check39 (by decide +kernel)))).append
          ((project (u:=1107) (Blocks.order 7) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check41)).append
              (project (u:=112) (Blocks.order 7) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      772387149591391328114857532797493671304102459403256427847350681979845129772194560499565296598474
      793029947155170747121993558792243019308090665399555174987619819769548631056813656159022573625181 2887 := by
  have q := later_sound
  exact (((((project (u:=156) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=42) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((project (u:=152) (Blocks.order 8) q check3 (by decide +kernel)).append
              (project (u:=107) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (project (u:=110) (Blocks.order 8) q check6 (by decide +kernel))).append
          ((project (u:=43) (Blocks.order 8) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((project (u:=112) (Blocks.order 8) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((project (u:=98) (Blocks.order 8) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check14))))).append
        (((project (u:=40) (Blocks.order 8) q check15 (by decide +kernel)).append
            ((project (u:=92) (Blocks.order 8) q check16 (by decide +kernel)).append
              (project (u:=114) (Blocks.order 8) q check17 (by decide +kernel)))).append
          ((project (u:=100) (Blocks.order 8) q check18 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (project (u:=58) (Blocks.order 8) q check20 (by decide +kernel))))))).append
    (((((project (u:=47) (Blocks.order 8) q check21 (by decide +kernel)).append
            (project (u:=49) (Blocks.order 8) q check22 (by decide +kernel))).append
          ((project (u:=56) (Blocks.order 8) q check23 (by decide +kernel)).append
            ((project (u:=105) (Blocks.order 8) q check24 (by decide +kernel)).append
              (project (u:=44) (Blocks.order 8) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            ((project (u:=95) (Blocks.order 8) q check27 (by decide +kernel)).append
              (project (u:=54) (Blocks.order 8) q check28 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 8) (selected q check29)).append
            ((project (u:=70) (Blocks.order 8) q check30 (by decide +kernel)).append
              (project (u:=61) (Blocks.order 8) q check31 (by decide +kernel)))))).append
      ((((project (u:=127) (Blocks.order 8) q check32 (by decide +kernel)).append
            (project (u:=155) (Blocks.order 8) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check34)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (project (u:=109) (Blocks.order 8) q check36 (by decide +kernel))))).append
        (((project (u:=194) (Blocks.order 8) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (project (u:=233) (Blocks.order 8) q check39 (by decide +kernel)))).append
          ((project (u:=162) (Blocks.order 8) q check40 (by decide +kernel)).append
            ((project (u:=102) (Blocks.order 8) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater59

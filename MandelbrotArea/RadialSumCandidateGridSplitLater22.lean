module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater22

/-!
# Individual orders in the later range, group 22
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater22
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443)
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824) 986353 := by
  have q := later_sound
  exact (((((project (u:=2341) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=38979) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=7777) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=4710) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=2363) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=13159) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=12198) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=9564) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=5107) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=3948) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=22933) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=104122) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=10230) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=7482) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=4227) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=1112) (Blocks.order 3) q check15 (by decide +kernel)).append
            (project (u:=1672) (Blocks.order 3) q check16 (by decide +kernel))).append
          ((project (u:=1542) (Blocks.order 3) q check17 (by decide +kernel)).append
            ((project (u:=17452) (Blocks.order 3) q check18 (by decide +kernel)).append
              (project (u:=4103) (Blocks.order 3) q check19 (by decide +kernel))))))).append
    (((((project (u:=3695) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=42279) (Blocks.order 3) q check21 (by decide +kernel))).append
          ((project (u:=3099) (Blocks.order 3) q check22 (by decide +kernel)).append
            ((project (u:=402157) (Blocks.order 3) q check23 (by decide +kernel)).append
              (project (u:=15165) (Blocks.order 3) q check24 (by decide +kernel))))).append
        (((project (u:=3535) (Blocks.order 3) q check25 (by decide +kernel)).append
            (project (u:=1872) (Blocks.order 3) q check26 (by decide +kernel))).append
          ((project (u:=22211) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=3481) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=3702) (Blocks.order 3) q check29 (by decide +kernel)))))).append
      ((((project (u:=1849) (Blocks.order 3) q check30 (by decide +kernel)).append
            (project (u:=117583) (Blocks.order 3) q check31 (by decide +kernel))).append
          ((project (u:=2992) (Blocks.order 3) q check32 (by decide +kernel)).append
            ((project (u:=7522) (Blocks.order 3) q check33 (by decide +kernel)).append
              (project (u:=1645) (Blocks.order 3) q check34 (by decide +kernel))))).append
        (((project (u:=43411) (Blocks.order 3) q check35 (by decide +kernel)).append
            (project (u:=3149) (Blocks.order 3) q check36 (by decide +kernel))).append
          ((project (u:=2167) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=19225) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=10593) (Blocks.order 3) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443)
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824) 566471 := by
  have q := later_sound
  exact (((((project (u:=419) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=2191) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1686) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=190582) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1410) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=32007) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=1979) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=1268) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=9074) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=8235) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=424) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=2888) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=7140) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=1461) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=196) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 4) (selected q check15)).append
            (skip_packet (Blocks.order 4) (selected q check16))).append
          ((project (u:=478) (Blocks.order 4) q check17 (by decide +kernel)).append
            ((project (u:=3152) (Blocks.order 4) q check18 (by decide +kernel)).append
              (project (u:=900) (Blocks.order 4) q check19 (by decide +kernel))))))).append
    (((((project (u:=12943) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=2778) (Blocks.order 4) q check21 (by decide +kernel))).append
          ((project (u:=994) (Blocks.order 4) q check22 (by decide +kernel)).append
            ((project (u:=333) (Blocks.order 4) q check23 (by decide +kernel)).append
              (project (u:=1919) (Blocks.order 4) q check24 (by decide +kernel))))).append
        (((project (u:=25693) (Blocks.order 4) q check25 (by decide +kernel)).append
            (project (u:=1834) (Blocks.order 4) q check26 (by decide +kernel))).append
          ((project (u:=1237) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=195096) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=7316) (Blocks.order 4) q check29 (by decide +kernel)))))).append
      ((((project (u:=1167) (Blocks.order 4) q check30 (by decide +kernel)).append
            (project (u:=870) (Blocks.order 4) q check31 (by decide +kernel))).append
          ((project (u:=8521) (Blocks.order 4) q check32 (by decide +kernel)).append
            ((project (u:=1000) (Blocks.order 4) q check33 (by decide +kernel)).append
              (project (u:=766) (Blocks.order 4) q check34 (by decide +kernel))))).append
        (((project (u:=614) (Blocks.order 4) q check35 (by decide +kernel)).append
            (project (u:=28099) (Blocks.order 4) q check36 (by decide +kernel))).append
          ((project (u:=936) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=1481) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=7384) (Blocks.order 4) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443)
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824) 1080455 := by
  have q := later_sound
  exact (((((project (u:=10089) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=404) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=502) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=245) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=10357) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=234) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=2869) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check7)).append
            ((project (u:=1225) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=374) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=1309) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=908) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=257) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=770) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=3298) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=992518) (Blocks.order 5) q check15 (by decide +kernel)).append
            (project (u:=12346) (Blocks.order 5) q check16 (by decide +kernel))).append
          ((project (u:=2266) (Blocks.order 5) q check17 (by decide +kernel)).append
            ((project (u:=545) (Blocks.order 5) q check18 (by decide +kernel)).append
              (project (u:=282) (Blocks.order 5) q check19 (by decide +kernel))))))).append
    (((((project (u:=1176) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=601) (Blocks.order 5) q check21 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check22)).append
            ((project (u:=3304) (Blocks.order 5) q check23 (by decide +kernel)).append
              (project (u:=69) (Blocks.order 5) q check24 (by decide +kernel))))).append
        (((project (u:=1376) (Blocks.order 5) q check25 (by decide +kernel)).append
            (project (u:=710) (Blocks.order 5) q check26 (by decide +kernel))).append
          ((project (u:=224) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=341) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=12798) (Blocks.order 5) q check29 (by decide +kernel)))))).append
      ((((project (u:=2178) (Blocks.order 5) q check30 (by decide +kernel)).append
            (project (u:=996) (Blocks.order 5) q check31 (by decide +kernel))).append
          ((project (u:=489) (Blocks.order 5) q check32 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check33)).append
              (skip_packet (Blocks.order 5) (selected q check34))))).append
        (((project (u:=874) (Blocks.order 5) q check35 (by decide +kernel)).append
            (project (u:=136) (Blocks.order 5) q check36 (by decide +kernel))).append
          ((project (u:=1653) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=196) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=12536) (Blocks.order 5) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443)
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824) 141957 := by
  have q := later_sound
  exact (((((project (u:=1497) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=705) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=1382) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=467) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=215) (Blocks.order 6) q check5 (by decide +kernel)).append
            (project (u:=178) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=952) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check8)).append
              (skip_packet (Blocks.order 6) (selected q check9)))))).append
      ((((project (u:=117) (Blocks.order 6) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((skip_packet (Blocks.order 6) (selected q check12)).append
            ((project (u:=322) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=1630) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=2650) (Blocks.order 6) q check15 (by decide +kernel)).append
            (project (u:=720) (Blocks.order 6) q check16 (by decide +kernel))).append
          ((project (u:=61595) (Blocks.order 6) q check17 (by decide +kernel)).append
            ((project (u:=185) (Blocks.order 6) q check18 (by decide +kernel)).append
              (project (u:=123) (Blocks.order 6) q check19 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check20)).append
            (project (u:=901) (Blocks.order 6) q check21 (by decide +kernel))).append
          ((project (u:=107) (Blocks.order 6) q check22 (by decide +kernel)).append
            ((project (u:=246) (Blocks.order 6) q check23 (by decide +kernel)).append
              (project (u:=223) (Blocks.order 6) q check24 (by decide +kernel))))).append
        (((project (u:=250) (Blocks.order 6) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check26))).append
          ((project (u:=114) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=951) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=558) (Blocks.order 6) q check29 (by decide +kernel)))))).append
      ((((project (u:=849) (Blocks.order 6) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check31))).append
          ((skip_packet (Blocks.order 6) (selected q check32)).append
            ((project (u:=117) (Blocks.order 6) q check33 (by decide +kernel)).append
              (project (u:=63713) (Blocks.order 6) q check34 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check35)).append
            (project (u:=123) (Blocks.order 6) q check36 (by decide +kernel))).append
          ((project (u:=163) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check38)).append
              (project (u:=904) (Blocks.order 6) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443)
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824) 24435 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=4569) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (skip_packet (Blocks.order 7) (selected q check11))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (project (u:=4780) (Blocks.order 7) q check14 (by decide +kernel))))).append
        (((project (u:=2998) (Blocks.order 7) q check15 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check16))).append
          ((skip_packet (Blocks.order 7) (selected q check17)).append
            ((project (u:=3288) (Blocks.order 7) q check18 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check19))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check20)).append
            (skip_packet (Blocks.order 7) (selected q check21))).append
          ((skip_packet (Blocks.order 7) (selected q check22)).append
            ((skip_packet (Blocks.order 7) (selected q check23)).append
              (skip_packet (Blocks.order 7) (selected q check24))))).append
        (((project (u:=4628) (Blocks.order 7) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check26))).append
          ((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check30)).append
            (skip_packet (Blocks.order 7) (selected q check31))).append
          ((skip_packet (Blocks.order 7) (selected q check32)).append
            ((project (u:=54) (Blocks.order 7) q check33 (by decide +kernel)).append
              (project (u:=4000) (Blocks.order 7) q check34 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check35)).append
            (project (u:=59) (Blocks.order 7) q check36 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (project (u:=59) (Blocks.order 7) q check39 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1669531211157325931445912360626244027069230057015897700042452517285450848762777765015569907405443)
      (-1605176012201799944821091012382305004535008216643297453783026694072248773337184511233461387780824) 4724 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=403) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (project (u:=300) (Blocks.order 8) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (skip_packet (Blocks.order 8) (selected q check11))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((skip_packet (Blocks.order 8) (selected q check13)).append
              (project (u:=718) (Blocks.order 8) q check14 (by decide +kernel))))).append
        (((project (u:=143) (Blocks.order 8) q check15 (by decide +kernel)).append
            (project (u:=542) (Blocks.order 8) q check16 (by decide +kernel))).append
          ((project (u:=448) (Blocks.order 8) q check17 (by decide +kernel)).append
            ((project (u:=153) (Blocks.order 8) q check18 (by decide +kernel)).append
              (project (u:=300) (Blocks.order 8) q check19 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check20)).append
            (skip_packet (Blocks.order 8) (selected q check21))).append
          ((skip_packet (Blocks.order 8) (selected q check22)).append
            ((skip_packet (Blocks.order 8) (selected q check23)).append
              (skip_packet (Blocks.order 8) (selected q check24))))).append
        (((project (u:=432) (Blocks.order 8) q check25 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check26))).append
          ((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))))).append
      ((((project (u:=299) (Blocks.order 8) q check30 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check31))).append
          ((skip_packet (Blocks.order 8) (selected q check32)).append
            ((skip_packet (Blocks.order 8) (selected q check33)).append
              (project (u:=696) (Blocks.order 8) q check34 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check35)).append
            (skip_packet (Blocks.order 8) (selected q check36))).append
          ((project (u:=290) (Blocks.order 8) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check38)).append
              (skip_packet (Blocks.order 8) (selected q check39)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater22

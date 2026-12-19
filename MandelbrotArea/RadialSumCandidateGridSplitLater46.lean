module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater46

/-!
# Individual orders in the later range, group 46
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater46
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971)
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620 1329601 := by
  have q := later_sound
  exact (((((project (u:=4575) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=5290) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=8984) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=5559) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=11482) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=10222) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=15950) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=16217) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=15018) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=11853) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=7037) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=1845) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=50849) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=5533) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=6145) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=5020) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=2973) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=92334) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=5395) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=1165) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=4600) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=278029) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=3530) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=4570) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=8514) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=1533) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=8097) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=1870) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=5405) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=9935) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=5651) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=5079) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=355430) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=1138) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=10165) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=4011) (Blocks.order 3) q check35 (by decide +kernel)))).append
          ((project (u:=1259) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=9407) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=14832) (Blocks.order 3) q check38 (by decide +kernel))))).append
        (((project (u:=1703) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=290416) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=6009) (Blocks.order 3) q check41 (by decide +kernel)))).append
          ((project (u:=5878) (Blocks.order 3) q check42 (by decide +kernel)).append
            ((project (u:=8900) (Blocks.order 3) q check43 (by decide +kernel)).append
              (project (u:=194) (Blocks.order 3) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971)
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620 239955 := by
  have q := later_sound
  exact (((((project (u:=319) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=696) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1845) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1141) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=1256) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2076) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=2005) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=2351) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=2270) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=2264) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=853) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=6176) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=4372) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=5267) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=876) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=979) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=546) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=9567) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=753) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=341) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=15575) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=478) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=1158) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=17363) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1014) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=23468) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=530) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=577) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=22749) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=1980) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=614) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=472) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=33499) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=2395) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=562) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=912) (Blocks.order 4) q check35 (by decide +kernel)))).append
          ((project (u:=23093) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=1908) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=1655) (Blocks.order 4) q check38 (by decide +kernel))))).append
        (((project (u:=25235) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=590) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=769) (Blocks.order 4) q check41 (by decide +kernel)))).append
          ((project (u:=16230) (Blocks.order 4) q check42 (by decide +kernel)).append
            ((project (u:=976) (Blocks.order 4) q check43 (by decide +kernel)).append
              (project (u:=200) (Blocks.order 4) q check44 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971)
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620 78411 := by
  have q := later_sound
  exact (((((project (u:=644) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=916) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1372) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check3)).append
              (project (u:=57) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=349) (Blocks.order 5) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check6)).append
              (skip_packet (Blocks.order 5) (selected q check7)))).append
          ((project (u:=133) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check9)).append
              (project (u:=1781) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=593) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=1046) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=22186) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=2557) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=85) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=359) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=912) (Blocks.order 5) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check18)))).append
          ((project (u:=10442) (Blocks.order 5) q check19 (by decide +kernel)).append
            ((project (u:=836) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=2082) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=1252) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=925) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=1369) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=2694) (Blocks.order 5) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check26))))).append
        (((project (u:=2778) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=1032) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=1450) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=2045) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=1294) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=1653) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=1566) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=1299) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=1761) (Blocks.order 5) q check35 (by decide +kernel)))).append
          ((project (u:=51) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=4276) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=41) (Blocks.order 5) q check38 (by decide +kernel))))).append
        (((project (u:=45) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=2717) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=1505) (Blocks.order 5) q check41 (by decide +kernel)))).append
          ((project (u:=2173) (Blocks.order 5) q check42 (by decide +kernel)).append
            ((project (u:=135) (Blocks.order 5) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971)
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620 11920 := by
  have q := later_sound
  exact (((((project (u:=57) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=206) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=231) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (skip_packet (Blocks.order 6) (selected q check4))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            ((project (u:=558) (Blocks.order 6) q check6 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check7)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((skip_packet (Blocks.order 6) (selected q check9)).append
              (project (u:=248) (Blocks.order 6) q check10 (by decide +kernel)))))).append
      ((((project (u:=794) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=426) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((project (u:=1343) (Blocks.order 6) q check13 (by decide +kernel)).append
            ((project (u:=292) (Blocks.order 6) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check15))))).append
        (((skip_packet (Blocks.order 6) (selected q check16)).append
            ((skip_packet (Blocks.order 6) (selected q check17)).append
              (project (u:=73) (Blocks.order 6) q check18 (by decide +kernel)))).append
          ((project (u:=1028) (Blocks.order 6) q check19 (by decide +kernel)).append
            ((project (u:=237) (Blocks.order 6) q check20 (by decide +kernel)).append
              (project (u:=70) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=404) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=161) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=187) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=403) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=155) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=267) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=425) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=186) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=290) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=368) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=319) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=428) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=191) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=192) (Blocks.order 6) q check35 (by decide +kernel)))).append
          ((project (u:=414) (Blocks.order 6) q check36 (by decide +kernel)).append
            ((project (u:=214) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=213) (Blocks.order 6) q check38 (by decide +kernel))))).append
        (((project (u:=328) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=381) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=187) (Blocks.order 6) q check41 (by decide +kernel)))).append
          ((project (u:=278) (Blocks.order 6) q check42 (by decide +kernel)).append
            ((project (u:=366) (Blocks.order 6) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971)
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620 3694 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((skip_packet (Blocks.order 7) (selected q check8)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((project (u:=148) (Blocks.order 7) q check11 (by decide +kernel)).append
            (project (u:=103) (Blocks.order 7) q check12 (by decide +kernel))).append
          ((project (u:=195) (Blocks.order 7) q check13 (by decide +kernel)).append
            ((project (u:=3077) (Blocks.order 7) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=68) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((skip_packet (Blocks.order 7) (selected q check28)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (skip_packet (Blocks.order 7) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35)))).append
          ((skip_packet (Blocks.order 7) (selected q check36)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (skip_packet (Blocks.order 7) (selected q check38))))).append
        (((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))).append
          ((skip_packet (Blocks.order 7) (selected q check42)).append
            ((project (u:=103) (Blocks.order 7) q check43 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check44)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-13277291173476152882696012639695230402726436243710947108619794754621137643367880027162793234971)
      130904695395062527571368079864993747805193132489773096889646687330546412637579834448425052504620 672 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((project (u:=204) (Blocks.order 8) q check3 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((project (u:=276) (Blocks.order 8) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((skip_packet (Blocks.order 8) (selected q check19)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((project (u:=192) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (skip_packet (Blocks.order 8) (selected q check29)))).append
          ((skip_packet (Blocks.order 8) (selected q check30)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35)))).append
          ((skip_packet (Blocks.order 8) (selected q check36)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38))))).append
        (((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))).append
          ((skip_packet (Blocks.order 8) (selected q check42)).append
            ((skip_packet (Blocks.order 8) (selected q check43)).append
              (skip_packet (Blocks.order 8) (selected q check44)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater46

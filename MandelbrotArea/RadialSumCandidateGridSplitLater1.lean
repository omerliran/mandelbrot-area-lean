module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater1

/-!
# Individual orders in the later range, group 1
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater1
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603) 2745949 := by
  have q := later_sound
  exact ((((((skip_packet (Blocks.order 3) check0).append
              ((project (u:=1894) (Blocks.order 3) q check1 (by decide +kernel)).append
                (project_one (v:=points2) (Blocks.order 3) q check2 (by decide +kernel)))).append
            (((project (u:=26) (Blocks.order 3) q check3 (by decide +kernel)).append
                (project_one (v:=points4) (Blocks.order 3) q check4 (by decide +kernel))).append
              ((project (u:=404) (Blocks.order 3) q check5 (by decide +kernel)).append
                (project_one (v:=points6) (Blocks.order 3) q check6 (by decide +kernel))))).append
          (((project (u:=63) (Blocks.order 3) q check7 (by decide +kernel)).append
              ((skip_packet (Blocks.order 3) check8).append
                (skip_packet (Blocks.order 3) check9))).append
            (((project (u:=578) (Blocks.order 3) q check10 (by decide +kernel)).append
                (project_one (v:=points11) (Blocks.order 3) q check11 (by decide +kernel))).append
              ((project (u:=3695) (Blocks.order 3) q check12 (by decide +kernel)).append
                (project (u:=73815) (Blocks.order 3) q check13 (by decide +kernel)))))).append
        ((((project (u:=3750) (Blocks.order 3) q check14 (by decide +kernel)).append
              ((project (u:=4721) (Blocks.order 3) q check15 (by decide +kernel)).append
                (project (u:=82793) (Blocks.order 3) q check16 (by decide +kernel)))).append
            (((project (u:=5063) (Blocks.order 3) q check17 (by decide +kernel)).append
                (project (u:=44146) (Blocks.order 3) q check18 (by decide +kernel))).append
              ((project (u:=18865) (Blocks.order 3) q check19 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check20)))).append
          ((((project (u:=342) (Blocks.order 3) q check21 (by decide +kernel)).append
                (project_one (v:=points22) (Blocks.order 3) q check22 (by decide +kernel))).append
              ((project (u:=113) (Blocks.order 3) q check23 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check24))).append
            (((project (u:=26) (Blocks.order 3) q check25 (by decide +kernel)).append
                (project_one (v:=points26) (Blocks.order 3) q check26 (by decide +kernel))).append
              ((project (u:=11691) (Blocks.order 3) q check27 (by decide +kernel)).append
                (project_one (v:=points28) (Blocks.order 3) q check28 (by decide +kernel))))))).append
      (((((project (u:=311) (Blocks.order 3) q check29 (by decide +kernel)).append
              ((project_one (v:=points30) (Blocks.order 3) q check30 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check31))).append
            (((skip_packet (Blocks.order 3) check32).append
                (project (u:=2361) (Blocks.order 3) q check33 (by decide +kernel))).append
              ((project_one (v:=points34) (Blocks.order 3) q check34 (by decide +kernel)).append
                (project_one (v:=points35) (Blocks.order 3) q check35 (by decide +kernel))))).append
          ((((project (u:=114) (Blocks.order 3) q check36 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check37)).append
              ((skip_packet (Blocks.order 3) (selected q check38)).append
                (skip_packet (Blocks.order 3) check39))).append
            (((project (u:=965) (Blocks.order 3) q check40 (by decide +kernel)).append
                (project_one (v:=points41) (Blocks.order 3) q check41 (by decide +kernel))).append
              ((project (u:=4418) (Blocks.order 3) q check42 (by decide +kernel)).append
                (project (u:=57420) (Blocks.order 3) q check43 (by decide +kernel)))))).append
        ((((project (u:=1318) (Blocks.order 3) q check44 (by decide +kernel)).append
              ((skip_packet (Blocks.order 3) check45).append
                (skip_packet (Blocks.order 3) (selected q check46)))).append
            (((project_one (v:=points47) (Blocks.order 3) q check47 (by decide +kernel)).append
                (project (u:=23) (Blocks.order 3) q check48 (by decide +kernel))).append
              ((skip_packet (Blocks.order 3) check49).append
                (project (u:=29) (Blocks.order 3) q check50 (by decide +kernel))))).append
          ((((project_one (v:=points51) (Blocks.order 3) q check51 (by decide +kernel)).append
                (project (u:=1899) (Blocks.order 3) q check52 (by decide +kernel))).append
              ((project_one (v:=points53) (Blocks.order 3) q check53 (by decide +kernel)).append
                (project (u:=38) (Blocks.order 3) q check54 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 3) check55).append
                (skip_packet (Blocks.order 3) (selected q check56))).append
              ((project_one (v:=points57) (Blocks.order 3) q check57 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check58))))))).append
    ((((((skip_packet (Blocks.order 3) (selected q check59)).append
              ((skip_packet (Blocks.order 3) check60).append
                (project (u:=720) (Blocks.order 3) q check61 (by decide +kernel)))).append
            (((project_one (v:=points62) (Blocks.order 3) q check62 (by decide +kernel)).append
                (project (u:=1071) (Blocks.order 3) q check63 (by decide +kernel))).append
              ((project_one (v:=points64) (Blocks.order 3) q check64 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check65)))).append
          ((((project (u:=25) (Blocks.order 3) q check66 (by decide +kernel)).append
                (project_one (v:=points67) (Blocks.order 3) q check67 (by decide +kernel))).append
              ((project (u:=31) (Blocks.order 3) q check68 (by decide +kernel)).append
                (project_one (v:=points69) (Blocks.order 3) q check69 (by decide +kernel)))).append
            (((project (u:=340) (Blocks.order 3) q check70 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check71)).append
              ((project_one (v:=points72) (Blocks.order 3) q check72 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check73))))).append
        ((((skip_packet (Blocks.order 3) (selected q check74)).append
              ((skip_packet (Blocks.order 3) check75).append
                (project (u:=486) (Blocks.order 3) q check76 (by decide +kernel)))).append
            (((project_one (v:=points77) (Blocks.order 3) q check77 (by decide +kernel)).append
                (project (u:=195) (Blocks.order 3) q check78 (by decide +kernel))).append
              ((skip_packet (Blocks.order 3) check79).append
                (project_one (v:=points80) (Blocks.order 3) q check80 (by decide +kernel))))).append
          ((((skip_packet (Blocks.order 3) check81).append
                (skip_packet (Blocks.order 3) check82)).append
              ((project (u:=77) (Blocks.order 3) q check83 (by decide +kernel)).append
                (skip_packet (Blocks.order 3) check84))).append
            (((skip_packet (Blocks.order 3) (selected q check85)).append
                (skip_packet (Blocks.order 3) check86)).append
              ((skip_packet (Blocks.order 3) (selected q check87)).append
                (skip_packet (Blocks.order 3) check88)))))).append
      (((((project (u:=430) (Blocks.order 3) q check89 (by decide +kernel)).append
              ((skip_packet (Blocks.order 3) (selected q check90)).append
                (skip_packet (Blocks.order 3) (selected q check91)))).append
            (((project (u:=57) (Blocks.order 3) q check92 (by decide +kernel)).append
                (project (u:=2191) (Blocks.order 3) q check93 (by decide +kernel))).append
              ((project (u:=149) (Blocks.order 3) q check94 (by decide +kernel)).append
                (project (u:=9420) (Blocks.order 3) q check95 (by decide +kernel))))).append
          ((((project (u:=18281) (Blocks.order 3) q check96 (by decide +kernel)).append
                (project (u:=27315) (Blocks.order 3) q check97 (by decide +kernel))).append
              ((project (u:=68949) (Blocks.order 3) q check98 (by decide +kernel)).append
                (project (u:=5398) (Blocks.order 3) q check99 (by decide +kernel)))).append
            (((project (u:=250785) (Blocks.order 3) q check100 (by decide +kernel)).append
                (project (u:=1427) (Blocks.order 3) q check101 (by decide +kernel))).append
              ((project (u:=8291) (Blocks.order 3) q check102 (by decide +kernel)).append
                (project (u:=22525) (Blocks.order 3) q check103 (by decide +kernel)))))).append
        ((((project (u:=16515) (Blocks.order 3) q check104 (by decide +kernel)).append
              ((project (u:=2138) (Blocks.order 3) q check105 (by decide +kernel)).append
                (project (u:=6305) (Blocks.order 3) q check106 (by decide +kernel)))).append
            (((project (u:=3159) (Blocks.order 3) q check107 (by decide +kernel)).append
                (project (u:=1753597) (Blocks.order 3) q check108 (by decide +kernel))).append
              ((project (u:=1604) (Blocks.order 3) q check109 (by decide +kernel)).append
                (project (u:=5916) (Blocks.order 3) q check110 (by decide +kernel))))).append
          ((((project (u:=8017) (Blocks.order 3) q check111 (by decide +kernel)).append
                (project (u:=4419) (Blocks.order 3) q check112 (by decide +kernel))).append
              ((project (u:=75693) (Blocks.order 3) q check113 (by decide +kernel)).append
                (project (u:=19064) (Blocks.order 3) q check114 (by decide +kernel)))).append
            (((project (u:=3699) (Blocks.order 3) q check115 (by decide +kernel)).append
                (project (u:=373) (Blocks.order 3) q check116 (by decide +kernel))).append
              ((project (u:=689) (Blocks.order 3) q check117 (by decide +kernel)).append
                (project (u:=4239) (Blocks.order 3) q check118 (by decide +kernel))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603) 372957 := by
  have q := later_sound
  exact ((((((skip_packet (Blocks.order 4) check0).append
              ((project (u:=306) (Blocks.order 4) q check1 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check2))).append
            (((skip_packet (Blocks.order 4) (selected q check3)).append
                (skip_packet (Blocks.order 4) check4)).append
              ((skip_packet (Blocks.order 4) (selected q check5)).append
                (skip_packet (Blocks.order 4) check6)))).append
          (((skip_packet (Blocks.order 4) (selected q check7)).append
              ((skip_packet (Blocks.order 4) check8).append
                (project_one (v:=points9) (Blocks.order 4) q check9 (by decide +kernel)))).append
            (((project (u:=26) (Blocks.order 4) q check10 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check11)).append
              ((project (u:=4311) (Blocks.order 4) q check12 (by decide +kernel)).append
                (project (u:=9765) (Blocks.order 4) q check13 (by decide +kernel)))))).append
        ((((project (u:=5256) (Blocks.order 4) q check14 (by decide +kernel)).append
              ((project (u:=6206) (Blocks.order 4) q check15 (by decide +kernel)).append
                (project (u:=6574) (Blocks.order 4) q check16 (by decide +kernel)))).append
            (((project (u:=5277) (Blocks.order 4) q check17 (by decide +kernel)).append
                (project (u:=6178) (Blocks.order 4) q check18 (by decide +kernel))).append
              ((project (u:=5511) (Blocks.order 4) q check19 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check20)))).append
          ((((project (u:=35) (Blocks.order 4) q check21 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check22)).append
              ((skip_packet (Blocks.order 4) (selected q check23)).append
                (project_one (v:=points24) (Blocks.order 4) q check24 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 4) (selected q check25)).append
                (skip_packet (Blocks.order 4) check26)).append
              ((project (u:=2219) (Blocks.order 4) q check27 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check28)))))).append
      (((((skip_packet (Blocks.order 4) (selected q check29)).append
              ((skip_packet (Blocks.order 4) check30).append
                (skip_packet (Blocks.order 4) check31))).append
            (((skip_packet (Blocks.order 4) check32).append
                (project (u:=324) (Blocks.order 4) q check33 (by decide +kernel))).append
              ((skip_packet (Blocks.order 4) check34).append
                (skip_packet (Blocks.order 4) check35)))).append
          ((((skip_packet (Blocks.order 4) (selected q check36)).append
                (skip_packet (Blocks.order 4) check37)).append
              ((project (u:=37) (Blocks.order 4) q check38 (by decide +kernel)).append
                (project_one (v:=points39) (Blocks.order 4) q check39 (by decide +kernel)))).append
            (((project (u:=40) (Blocks.order 4) q check40 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check41)).append
              ((project (u:=5855) (Blocks.order 4) q check42 (by decide +kernel)).append
                (project (u:=6546) (Blocks.order 4) q check43 (by decide +kernel)))))).append
        ((((project (u:=4361) (Blocks.order 4) q check44 (by decide +kernel)).append
              ((skip_packet (Blocks.order 4) check45).append
                (project (u:=17) (Blocks.order 4) q check46 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 4) check47).append
                (skip_packet (Blocks.order 4) (selected q check48))).append
              ((project_one (v:=points49) (Blocks.order 4) q check49 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) (selected q check50))))).append
          ((((skip_packet (Blocks.order 4) check51).append
                (project (u:=559) (Blocks.order 4) q check52 (by decide +kernel))).append
              ((skip_packet (Blocks.order 4) check53).append
                (skip_packet (Blocks.order 4) (selected q check54)))).append
            (((skip_packet (Blocks.order 4) check55).append
                (project (u:=59) (Blocks.order 4) q check56 (by decide +kernel))).append
              ((skip_packet (Blocks.order 4) check57).append
                (skip_packet (Blocks.order 4) check58))))))).append
    ((((((project (u:=32) (Blocks.order 4) q check59 (by decide +kernel)).append
              ((project_one (v:=points60) (Blocks.order 4) q check60 (by decide +kernel)).append
                (project (u:=32) (Blocks.order 4) q check61 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 4) check62).append
                (project (u:=2372) (Blocks.order 4) q check63 (by decide +kernel))).append
              ((skip_packet (Blocks.order 4) check64).append
                (project_one (v:=points65) (Blocks.order 4) q check65 (by decide +kernel))))).append
          ((((skip_packet (Blocks.order 4) (selected q check66)).append
                (skip_packet (Blocks.order 4) check67)).append
              ((project (u:=73) (Blocks.order 4) q check68 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check69))).append
            (((skip_packet (Blocks.order 4) (selected q check70)).append
                (skip_packet (Blocks.order 4) check71)).append
              ((skip_packet (Blocks.order 4) check72).append
                (skip_packet (Blocks.order 4) check73))))).append
        ((((project (u:=28) (Blocks.order 4) q check74 (by decide +kernel)).append
              ((project_one (v:=points75) (Blocks.order 4) q check75 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) (selected q check76)))).append
            (((skip_packet (Blocks.order 4) check77).append
                (skip_packet (Blocks.order 4) (selected q check78))).append
              ((project_one (v:=points79) (Blocks.order 4) q check79 (by decide +kernel)).append
                (skip_packet (Blocks.order 4) check80)))).append
          ((((skip_packet (Blocks.order 4) check81).append
                (project_one (v:=points82) (Blocks.order 4) q check82 (by decide +kernel))).append
              ((skip_packet (Blocks.order 4) (selected q check83)).append
                (skip_packet (Blocks.order 4) check84))).append
            (((skip_packet (Blocks.order 4) (selected q check85)).append
                (skip_packet (Blocks.order 4) check86)).append
              ((skip_packet (Blocks.order 4) (selected q check87)).append
                (skip_packet (Blocks.order 4) check88)))))).append
      (((((project (u:=5522) (Blocks.order 4) q check89 (by decide +kernel)).append
              ((project (u:=13655) (Blocks.order 4) q check90 (by decide +kernel)).append
                (project (u:=85745) (Blocks.order 4) q check91 (by decide +kernel)))).append
            (((project (u:=14681) (Blocks.order 4) q check92 (by decide +kernel)).append
                (project (u:=5333) (Blocks.order 4) q check93 (by decide +kernel))).append
              ((project (u:=2862) (Blocks.order 4) q check94 (by decide +kernel)).append
                (project (u:=976) (Blocks.order 4) q check95 (by decide +kernel))))).append
          ((((project (u:=2981) (Blocks.order 4) q check96 (by decide +kernel)).append
                (project (u:=5091) (Blocks.order 4) q check97 (by decide +kernel))).append
              ((project (u:=777) (Blocks.order 4) q check98 (by decide +kernel)).append
                (project (u:=16172) (Blocks.order 4) q check99 (by decide +kernel)))).append
            (((project (u:=1294) (Blocks.order 4) q check100 (by decide +kernel)).append
                (project (u:=371) (Blocks.order 4) q check101 (by decide +kernel))).append
              ((project (u:=2597) (Blocks.order 4) q check102 (by decide +kernel)).append
                (project (u:=1254) (Blocks.order 4) q check103 (by decide +kernel)))))).append
        ((((project (u:=1679) (Blocks.order 4) q check104 (by decide +kernel)).append
              ((project (u:=1651) (Blocks.order 4) q check105 (by decide +kernel)).append
                (project (u:=96501) (Blocks.order 4) q check106 (by decide +kernel)))).append
            (((project (u:=770) (Blocks.order 4) q check107 (by decide +kernel)).append
                (project (u:=1213) (Blocks.order 4) q check108 (by decide +kernel))).append
              ((project (u:=458) (Blocks.order 4) q check109 (by decide +kernel)).append
                (project (u:=2420) (Blocks.order 4) q check110 (by decide +kernel))))).append
          ((((project (u:=19477) (Blocks.order 4) q check111 (by decide +kernel)).append
                (project (u:=411) (Blocks.order 4) q check112 (by decide +kernel))).append
              ((project (u:=7383) (Blocks.order 4) q check113 (by decide +kernel)).append
                (project (u:=2309) (Blocks.order 4) q check114 (by decide +kernel)))).append
            (((project (u:=515) (Blocks.order 4) q check115 (by decide +kernel)).append
                (project (u:=27) (Blocks.order 4) q check116 (by decide +kernel))).append
              ((project (u:=138) (Blocks.order 4) q check117 (by decide +kernel)).append
                (project (u:=394) (Blocks.order 4) q check118 (by decide +kernel))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603) 892383 := by
  have q := later_sound
  exact ((((((project_one (v:=points0) (Blocks.order 5) q check0 (by decide +kernel)).append
              ((project (u:=593) (Blocks.order 5) q check1 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) check2))).append
            (((skip_packet (Blocks.order 5) (selected q check3)).append
                (skip_packet (Blocks.order 5) check4)).append
              ((skip_packet (Blocks.order 5) (selected q check5)).append
                (skip_packet (Blocks.order 5) check6)))).append
          (((skip_packet (Blocks.order 5) (selected q check7)).append
              ((project_one (v:=points8) (Blocks.order 5) q check8 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) check9))).append
            (((project (u:=180) (Blocks.order 5) q check10 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) check11)).append
              ((project (u:=1081) (Blocks.order 5) q check12 (by decide +kernel)).append
                (project (u:=1214) (Blocks.order 5) q check13 (by decide +kernel)))))).append
        ((((project (u:=1136) (Blocks.order 5) q check14 (by decide +kernel)).append
              ((project (u:=1193) (Blocks.order 5) q check15 (by decide +kernel)).append
                (project (u:=889) (Blocks.order 5) q check16 (by decide +kernel)))).append
            (((project (u:=623) (Blocks.order 5) q check17 (by decide +kernel)).append
                (project (u:=1244) (Blocks.order 5) q check18 (by decide +kernel))).append
              ((project (u:=1109) (Blocks.order 5) q check19 (by decide +kernel)).append
                (project_one (v:=points20) (Blocks.order 5) q check20 (by decide +kernel))))).append
          ((((project (u:=57) (Blocks.order 5) q check21 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) check22)).append
              ((skip_packet (Blocks.order 5) (selected q check23)).append
                (skip_packet (Blocks.order 5) check24))).append
            (((skip_packet (Blocks.order 5) (selected q check25)).append
                (skip_packet (Blocks.order 5) check26)).append
              ((project (u:=198) (Blocks.order 5) q check27 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) check28)))))).append
      (((((skip_packet (Blocks.order 5) (selected q check29)).append
              ((skip_packet (Blocks.order 5) check30).append
                (skip_packet (Blocks.order 5) check31))).append
            (((project_one (v:=points32) (Blocks.order 5) q check32 (by decide +kernel)).append
                (project (u:=380) (Blocks.order 5) q check33 (by decide +kernel))).append
              ((skip_packet (Blocks.order 5) check34).append
                (skip_packet (Blocks.order 5) check35)))).append
          ((((skip_packet (Blocks.order 5) (selected q check36)).append
                (project_one (v:=points37) (Blocks.order 5) q check37 (by decide +kernel))).append
              ((skip_packet (Blocks.order 5) (selected q check38)).append
                (skip_packet (Blocks.order 5) check39))).append
            (((project (u:=276) (Blocks.order 5) q check40 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) check41)).append
              ((project (u:=1429) (Blocks.order 5) q check42 (by decide +kernel)).append
                (project (u:=992) (Blocks.order 5) q check43 (by decide +kernel)))))).append
        ((((project (u:=560) (Blocks.order 5) q check44 (by decide +kernel)).append
              ((project_one (v:=points45) (Blocks.order 5) q check45 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) (selected q check46)))).append
            (((skip_packet (Blocks.order 5) check47).append
                (skip_packet (Blocks.order 5) (selected q check48))).append
              ((skip_packet (Blocks.order 5) check49).append
                (skip_packet (Blocks.order 5) (selected q check50))))).append
          ((((skip_packet (Blocks.order 5) check51).append
                (project (u:=137) (Blocks.order 5) q check52 (by decide +kernel))).append
              ((skip_packet (Blocks.order 5) check53).append
                (skip_packet (Blocks.order 5) (selected q check54)))).append
            (((project_one (v:=points55) (Blocks.order 5) q check55 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) (selected q check56))).append
              ((skip_packet (Blocks.order 5) check57).append
                (project_one (v:=points58) (Blocks.order 5) q check58 (by decide +kernel)))))))).append
    ((((((skip_packet (Blocks.order 5) (selected q check59)).append
              ((skip_packet (Blocks.order 5) check60).append
                (project (u:=208) (Blocks.order 5) q check61 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 5) check62).append
                (project (u:=402) (Blocks.order 5) q check63 (by decide +kernel))).append
              ((skip_packet (Blocks.order 5) check64).append
                (skip_packet (Blocks.order 5) check65)))).append
          ((((skip_packet (Blocks.order 5) (selected q check66)).append
                (skip_packet (Blocks.order 5) check67)).append
              ((skip_packet (Blocks.order 5) (selected q check68)).append
                (skip_packet (Blocks.order 5) check69))).append
            (((skip_packet (Blocks.order 5) (selected q check70)).append
                (project_one (v:=points71) (Blocks.order 5) q check71 (by decide +kernel))).append
              ((skip_packet (Blocks.order 5) check72).append
                (project_one (v:=points73) (Blocks.order 5) q check73 (by decide +kernel)))))).append
        ((((skip_packet (Blocks.order 5) (selected q check74)).append
              ((skip_packet (Blocks.order 5) check75).append
                (skip_packet (Blocks.order 5) (selected q check76)))).append
            (((skip_packet (Blocks.order 5) check77).append
                (project (u:=99) (Blocks.order 5) q check78 (by decide +kernel))).append
              ((skip_packet (Blocks.order 5) check79).append
                (skip_packet (Blocks.order 5) check80)))).append
          ((((project_one (v:=points81) (Blocks.order 5) q check81 (by decide +kernel)).append
                (skip_packet (Blocks.order 5) check82)).append
              ((skip_packet (Blocks.order 5) (selected q check83)).append
                (skip_packet (Blocks.order 5) check84))).append
            (((skip_packet (Blocks.order 5) (selected q check85)).append
                (skip_packet (Blocks.order 5) check86)).append
              ((project (u:=4577) (Blocks.order 5) q check87 (by decide +kernel)).append
                (project_one (v:=points88) (Blocks.order 5) q check88 (by decide +kernel))))))).append
      (((((project (u:=1870) (Blocks.order 5) q check89 (by decide +kernel)).append
              ((project (u:=4560) (Blocks.order 5) q check90 (by decide +kernel)).append
                (project (u:=1321) (Blocks.order 5) q check91 (by decide +kernel)))).append
            (((project (u:=1061) (Blocks.order 5) q check92 (by decide +kernel)).append
                (project (u:=6711) (Blocks.order 5) q check93 (by decide +kernel))).append
              ((project (u:=1282) (Blocks.order 5) q check94 (by decide +kernel)).append
                (project (u:=165) (Blocks.order 5) q check95 (by decide +kernel))))).append
          ((((project (u:=402) (Blocks.order 5) q check96 (by decide +kernel)).append
                (project (u:=1582) (Blocks.order 5) q check97 (by decide +kernel))).append
              ((project (u:=1342) (Blocks.order 5) q check98 (by decide +kernel)).append
                (project (u:=8722) (Blocks.order 5) q check99 (by decide +kernel)))).append
            (((project (u:=961) (Blocks.order 5) q check100 (by decide +kernel)).append
                (project (u:=6246) (Blocks.order 5) q check101 (by decide +kernel))).append
              ((project (u:=51) (Blocks.order 5) q check102 (by decide +kernel)).append
                (project (u:=291) (Blocks.order 5) q check103 (by decide +kernel)))))).append
        ((((project (u:=7044) (Blocks.order 5) q check104 (by decide +kernel)).append
              ((project (u:=4720) (Blocks.order 5) q check105 (by decide +kernel)).append
                (project (u:=549) (Blocks.order 5) q check106 (by decide +kernel)))).append
            (((project (u:=1276) (Blocks.order 5) q check107 (by decide +kernel)).append
                (project (u:=211) (Blocks.order 5) q check108 (by decide +kernel))).append
              ((project (u:=6171) (Blocks.order 5) q check109 (by decide +kernel)).append
                (project (u:=423) (Blocks.order 5) q check110 (by decide +kernel))))).append
          ((((project (u:=1567) (Blocks.order 5) q check111 (by decide +kernel)).append
                (project (u:=335) (Blocks.order 5) q check112 (by decide +kernel))).append
              ((project (u:=729) (Blocks.order 5) q check113 (by decide +kernel)).append
                (project (u:=114) (Blocks.order 5) q check114 (by decide +kernel)))).append
            (((project (u:=10035) (Blocks.order 5) q check115 (by decide +kernel)).append
                (project (u:=615449) (Blocks.order 5) q check116 (by decide +kernel))).append
              ((project (u:=7624) (Blocks.order 5) q check117 (by decide +kernel)).append
                (project (u:=1299) (Blocks.order 5) q check118 (by decide +kernel))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603) 127999 := by
  have q := later_sound
  exact ((((((skip_packet (Blocks.order 6) check0).append
              ((project (u:=64) (Blocks.order 6) q check1 (by decide +kernel)).append
                (skip_packet (Blocks.order 6) check2))).append
            (((skip_packet (Blocks.order 6) (selected q check3)).append
                (skip_packet (Blocks.order 6) check4)).append
              ((skip_packet (Blocks.order 6) (selected q check5)).append
                (skip_packet (Blocks.order 6) check6)))).append
          (((skip_packet (Blocks.order 6) (selected q check7)).append
              ((skip_packet (Blocks.order 6) check8).append
                (skip_packet (Blocks.order 6) check9))).append
            (((skip_packet (Blocks.order 6) (selected q check10)).append
                (skip_packet (Blocks.order 6) check11)).append
              ((project (u:=31) (Blocks.order 6) q check12 (by decide +kernel)).append
                (skip_packet (Blocks.order 6) (selected q check13)))))).append
        ((((project (u:=34) (Blocks.order 6) q check14 (by decide +kernel)).append
              ((project (u:=31) (Blocks.order 6) q check15 (by decide +kernel)).append
                (skip_packet (Blocks.order 6) (selected q check16)))).append
            (((skip_packet (Blocks.order 6) (selected q check17)).append
                (skip_packet (Blocks.order 6) (selected q check18))).append
              ((skip_packet (Blocks.order 6) (selected q check19)).append
                (skip_packet (Blocks.order 6) check20)))).append
          ((((skip_packet (Blocks.order 6) (selected q check21)).append
                (skip_packet (Blocks.order 6) check22)).append
              ((skip_packet (Blocks.order 6) (selected q check23)).append
                (skip_packet (Blocks.order 6) check24))).append
            (((skip_packet (Blocks.order 6) (selected q check25)).append
                (skip_packet (Blocks.order 6) check26)).append
              ((skip_packet (Blocks.order 6) (selected q check27)).append
                (skip_packet (Blocks.order 6) check28)))))).append
      (((((skip_packet (Blocks.order 6) (selected q check29)).append
              ((skip_packet (Blocks.order 6) check30).append
                (project_one (v:=points31) (Blocks.order 6) q check31 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 6) check32).append
                (project (u:=110) (Blocks.order 6) q check33 (by decide +kernel))).append
              ((skip_packet (Blocks.order 6) check34).append
                (skip_packet (Blocks.order 6) check35)))).append
          ((((skip_packet (Blocks.order 6) (selected q check36)).append
                (skip_packet (Blocks.order 6) check37)).append
              ((skip_packet (Blocks.order 6) (selected q check38)).append
                (skip_packet (Blocks.order 6) check39))).append
            (((skip_packet (Blocks.order 6) (selected q check40)).append
                (skip_packet (Blocks.order 6) check41)).append
              ((project (u:=37) (Blocks.order 6) q check42 (by decide +kernel)).append
                (skip_packet (Blocks.order 6) (selected q check43)))))).append
        ((((skip_packet (Blocks.order 6) (selected q check44)).append
              ((skip_packet (Blocks.order 6) check45).append
                (skip_packet (Blocks.order 6) (selected q check46)))).append
            (((skip_packet (Blocks.order 6) check47).append
                (skip_packet (Blocks.order 6) (selected q check48))).append
              ((skip_packet (Blocks.order 6) check49).append
                (skip_packet (Blocks.order 6) (selected q check50))))).append
          ((((skip_packet (Blocks.order 6) check51).append
                (skip_packet (Blocks.order 6) (selected q check52))).append
              ((skip_packet (Blocks.order 6) check53).append
                (skip_packet (Blocks.order 6) (selected q check54)))).append
            (((skip_packet (Blocks.order 6) check55).append
                (skip_packet (Blocks.order 6) (selected q check56))).append
              ((skip_packet (Blocks.order 6) check57).append
                (skip_packet (Blocks.order 6) check58))))))).append
    ((((((skip_packet (Blocks.order 6) (selected q check59)).append
              ((skip_packet (Blocks.order 6) check60).append
                (skip_packet (Blocks.order 6) (selected q check61)))).append
            (((skip_packet (Blocks.order 6) check62).append
                (skip_packet (Blocks.order 6) (selected q check63))).append
              ((skip_packet (Blocks.order 6) check64).append
                (skip_packet (Blocks.order 6) check65)))).append
          ((((skip_packet (Blocks.order 6) (selected q check66)).append
                (skip_packet (Blocks.order 6) check67)).append
              ((skip_packet (Blocks.order 6) (selected q check68)).append
                (skip_packet (Blocks.order 6) check69))).append
            (((skip_packet (Blocks.order 6) (selected q check70)).append
                (skip_packet (Blocks.order 6) check71)).append
              ((skip_packet (Blocks.order 6) check72).append
                (skip_packet (Blocks.order 6) check73))))).append
        ((((skip_packet (Blocks.order 6) (selected q check74)).append
              ((skip_packet (Blocks.order 6) check75).append
                (skip_packet (Blocks.order 6) (selected q check76)))).append
            (((skip_packet (Blocks.order 6) check77).append
                (skip_packet (Blocks.order 6) (selected q check78))).append
              ((skip_packet (Blocks.order 6) check79).append
                (skip_packet (Blocks.order 6) check80)))).append
          ((((skip_packet (Blocks.order 6) check81).append
                (skip_packet (Blocks.order 6) check82)).append
              ((skip_packet (Blocks.order 6) (selected q check83)).append
                (skip_packet (Blocks.order 6) check84))).append
            (((project (u:=168) (Blocks.order 6) q check85 (by decide +kernel)).append
                (project_one (v:=points86) (Blocks.order 6) q check86 (by decide +kernel))).append
              ((project (u:=188) (Blocks.order 6) q check87 (by decide +kernel)).append
                (skip_packet (Blocks.order 6) check88)))))).append
      (((((project (u:=342) (Blocks.order 6) q check89 (by decide +kernel)).append
              ((project (u:=1119) (Blocks.order 6) q check90 (by decide +kernel)).append
                (project (u:=389) (Blocks.order 6) q check91 (by decide +kernel)))).append
            (((project (u:=29225) (Blocks.order 6) q check92 (by decide +kernel)).append
                (project (u:=429) (Blocks.order 6) q check93 (by decide +kernel))).append
              ((project (u:=542) (Blocks.order 6) q check94 (by decide +kernel)).append
                (project (u:=71) (Blocks.order 6) q check95 (by decide +kernel))))).append
          ((((project (u:=839) (Blocks.order 6) q check96 (by decide +kernel)).append
                (skip_packet (Blocks.order 6) (selected q check97))).append
              ((project (u:=57) (Blocks.order 6) q check98 (by decide +kernel)).append
                (project (u:=964) (Blocks.order 6) q check99 (by decide +kernel)))).append
            (((project (u:=123) (Blocks.order 6) q check100 (by decide +kernel)).append
                (project (u:=1092) (Blocks.order 6) q check101 (by decide +kernel))).append
              ((project (u:=696) (Blocks.order 6) q check102 (by decide +kernel)).append
                (project (u:=42002) (Blocks.order 6) q check103 (by decide +kernel)))))).append
        ((((project (u:=889) (Blocks.order 6) q check104 (by decide +kernel)).append
              ((project (u:=535) (Blocks.order 6) q check105 (by decide +kernel)).append
                (skip_packet (Blocks.order 6) (selected q check106)))).append
            (((project (u:=880) (Blocks.order 6) q check107 (by decide +kernel)).append
                (project (u:=423) (Blocks.order 6) q check108 (by decide +kernel))).append
              ((project (u:=334) (Blocks.order 6) q check109 (by decide +kernel)).append
                (project (u:=484) (Blocks.order 6) q check110 (by decide +kernel))))).append
          ((((project (u:=149) (Blocks.order 6) q check111 (by decide +kernel)).append
                (project (u:=671) (Blocks.order 6) q check112 (by decide +kernel))).append
              ((project (u:=80) (Blocks.order 6) q check113 (by decide +kernel)).append
                (project (u:=426) (Blocks.order 6) q check114 (by decide +kernel)))).append
            (((project (u:=672) (Blocks.order 6) q check115 (by decide +kernel)).append
                (project (u:=34385) (Blocks.order 6) q check116 (by decide +kernel))).append
              ((project (u:=995) (Blocks.order 6) q check117 (by decide +kernel)).append
                (project (u:=313) (Blocks.order 6) q check118 (by decide +kernel))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603) 22517 := by
  have q := later_sound
  exact ((((((skip_packet (Blocks.order 7) check0).append
              ((skip_packet (Blocks.order 7) (selected q check1)).append
                (skip_packet (Blocks.order 7) check2))).append
            (((skip_packet (Blocks.order 7) (selected q check3)).append
                (skip_packet (Blocks.order 7) check4)).append
              ((skip_packet (Blocks.order 7) (selected q check5)).append
                (skip_packet (Blocks.order 7) check6)))).append
          (((skip_packet (Blocks.order 7) (selected q check7)).append
              ((skip_packet (Blocks.order 7) check8).append
                (skip_packet (Blocks.order 7) check9))).append
            (((skip_packet (Blocks.order 7) (selected q check10)).append
                (skip_packet (Blocks.order 7) check11)).append
              ((skip_packet (Blocks.order 7) (selected q check12)).append
                (skip_packet (Blocks.order 7) (selected q check13)))))).append
        ((((skip_packet (Blocks.order 7) (selected q check14)).append
              ((skip_packet (Blocks.order 7) (selected q check15)).append
                (skip_packet (Blocks.order 7) (selected q check16)))).append
            (((skip_packet (Blocks.order 7) (selected q check17)).append
                (skip_packet (Blocks.order 7) (selected q check18))).append
              ((skip_packet (Blocks.order 7) (selected q check19)).append
                (skip_packet (Blocks.order 7) check20)))).append
          ((((skip_packet (Blocks.order 7) (selected q check21)).append
                (skip_packet (Blocks.order 7) check22)).append
              ((skip_packet (Blocks.order 7) (selected q check23)).append
                (skip_packet (Blocks.order 7) check24))).append
            (((skip_packet (Blocks.order 7) (selected q check25)).append
                (skip_packet (Blocks.order 7) check26)).append
              ((skip_packet (Blocks.order 7) (selected q check27)).append
                (skip_packet (Blocks.order 7) check28)))))).append
      (((((skip_packet (Blocks.order 7) (selected q check29)).append
              ((skip_packet (Blocks.order 7) check30).append
                (skip_packet (Blocks.order 7) check31))).append
            (((skip_packet (Blocks.order 7) check32).append
                (skip_packet (Blocks.order 7) (selected q check33))).append
              ((skip_packet (Blocks.order 7) check34).append
                (skip_packet (Blocks.order 7) check35)))).append
          ((((skip_packet (Blocks.order 7) (selected q check36)).append
                (skip_packet (Blocks.order 7) check37)).append
              ((skip_packet (Blocks.order 7) (selected q check38)).append
                (skip_packet (Blocks.order 7) check39))).append
            (((skip_packet (Blocks.order 7) (selected q check40)).append
                (skip_packet (Blocks.order 7) check41)).append
              ((skip_packet (Blocks.order 7) (selected q check42)).append
                (skip_packet (Blocks.order 7) (selected q check43)))))).append
        ((((skip_packet (Blocks.order 7) (selected q check44)).append
              ((skip_packet (Blocks.order 7) check45).append
                (skip_packet (Blocks.order 7) (selected q check46)))).append
            (((skip_packet (Blocks.order 7) check47).append
                (skip_packet (Blocks.order 7) (selected q check48))).append
              ((skip_packet (Blocks.order 7) check49).append
                (skip_packet (Blocks.order 7) (selected q check50))))).append
          ((((skip_packet (Blocks.order 7) check51).append
                (skip_packet (Blocks.order 7) (selected q check52))).append
              ((skip_packet (Blocks.order 7) check53).append
                (skip_packet (Blocks.order 7) (selected q check54)))).append
            (((skip_packet (Blocks.order 7) check55).append
                (skip_packet (Blocks.order 7) (selected q check56))).append
              ((skip_packet (Blocks.order 7) check57).append
                (skip_packet (Blocks.order 7) check58))))))).append
    ((((((skip_packet (Blocks.order 7) (selected q check59)).append
              ((skip_packet (Blocks.order 7) check60).append
                (skip_packet (Blocks.order 7) (selected q check61)))).append
            (((skip_packet (Blocks.order 7) check62).append
                (skip_packet (Blocks.order 7) (selected q check63))).append
              ((skip_packet (Blocks.order 7) check64).append
                (skip_packet (Blocks.order 7) check65)))).append
          ((((skip_packet (Blocks.order 7) (selected q check66)).append
                (skip_packet (Blocks.order 7) check67)).append
              ((skip_packet (Blocks.order 7) (selected q check68)).append
                (skip_packet (Blocks.order 7) check69))).append
            (((skip_packet (Blocks.order 7) (selected q check70)).append
                (skip_packet (Blocks.order 7) check71)).append
              ((skip_packet (Blocks.order 7) check72).append
                (skip_packet (Blocks.order 7) check73))))).append
        ((((skip_packet (Blocks.order 7) (selected q check74)).append
              ((skip_packet (Blocks.order 7) check75).append
                (skip_packet (Blocks.order 7) (selected q check76)))).append
            (((skip_packet (Blocks.order 7) check77).append
                (skip_packet (Blocks.order 7) (selected q check78))).append
              ((skip_packet (Blocks.order 7) check79).append
                (skip_packet (Blocks.order 7) check80)))).append
          ((((skip_packet (Blocks.order 7) check81).append
                (skip_packet (Blocks.order 7) check82)).append
              ((skip_packet (Blocks.order 7) (selected q check83)).append
                (project_one (v:=points84) (Blocks.order 7) q check84 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 7) (selected q check85)).append
                (skip_packet (Blocks.order 7) check86)).append
              ((project (u:=1306) (Blocks.order 7) q check87 (by decide +kernel)).append
                (skip_packet (Blocks.order 7) check88)))))).append
      (((((skip_packet (Blocks.order 7) (selected q check89)).append
              ((project (u:=1953) (Blocks.order 7) q check90 (by decide +kernel)).append
                (skip_packet (Blocks.order 7) (selected q check91)))).append
            (((project (u:=1561) (Blocks.order 7) q check92 (by decide +kernel)).append
                (project (u:=2097) (Blocks.order 7) q check93 (by decide +kernel))).append
              ((skip_packet (Blocks.order 7) (selected q check94)).append
                (skip_packet (Blocks.order 7) (selected q check95))))).append
          ((((project (u:=47) (Blocks.order 7) q check96 (by decide +kernel)).append
                (skip_packet (Blocks.order 7) (selected q check97))).append
              ((project (u:=2741) (Blocks.order 7) q check98 (by decide +kernel)).append
                (skip_packet (Blocks.order 7) (selected q check99)))).append
            (((skip_packet (Blocks.order 7) (selected q check100)).append
                (project (u:=125) (Blocks.order 7) q check101 (by decide +kernel))).append
              ((project (u:=3106) (Blocks.order 7) q check102 (by decide +kernel)).append
                (skip_packet (Blocks.order 7) (selected q check103)))))).append
        ((((skip_packet (Blocks.order 7) (selected q check104)).append
              ((skip_packet (Blocks.order 7) (selected q check105)).append
                (skip_packet (Blocks.order 7) (selected q check106)))).append
            (((skip_packet (Blocks.order 7) (selected q check107)).append
                (skip_packet (Blocks.order 7) (selected q check108))).append
              ((skip_packet (Blocks.order 7) (selected q check109)).append
                (skip_packet (Blocks.order 7) (selected q check110))))).append
          ((((project (u:=2825) (Blocks.order 7) q check111 (by decide +kernel)).append
                (project (u:=55) (Blocks.order 7) q check112 (by decide +kernel))).append
              ((skip_packet (Blocks.order 7) (selected q check113)).append
                (project (u:=2654) (Blocks.order 7) q check114 (by decide +kernel)))).append
            (((skip_packet (Blocks.order 7) (selected q check115)).append
                (project (u:=1711) (Blocks.order 7) q check116 (by decide +kernel))).append
              ((skip_packet (Blocks.order 7) (selected q check117)).append
                (project (u:=1961) (Blocks.order 7) q check118 (by decide +kernel))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      (-2949421020829246725111186189594342725797760260578511070543992483718709907941695137524851224675603) 4274 := by
  have q := later_sound
  exact ((((((skip_packet (Blocks.order 8) check0).append
              ((skip_packet (Blocks.order 8) (selected q check1)).append
                (skip_packet (Blocks.order 8) check2))).append
            (((skip_packet (Blocks.order 8) (selected q check3)).append
                (skip_packet (Blocks.order 8) check4)).append
              ((skip_packet (Blocks.order 8) (selected q check5)).append
                (skip_packet (Blocks.order 8) check6)))).append
          (((skip_packet (Blocks.order 8) (selected q check7)).append
              ((skip_packet (Blocks.order 8) check8).append
                (skip_packet (Blocks.order 8) check9))).append
            (((skip_packet (Blocks.order 8) (selected q check10)).append
                (skip_packet (Blocks.order 8) check11)).append
              ((skip_packet (Blocks.order 8) (selected q check12)).append
                (skip_packet (Blocks.order 8) (selected q check13)))))).append
        ((((skip_packet (Blocks.order 8) (selected q check14)).append
              ((skip_packet (Blocks.order 8) (selected q check15)).append
                (skip_packet (Blocks.order 8) (selected q check16)))).append
            (((skip_packet (Blocks.order 8) (selected q check17)).append
                (skip_packet (Blocks.order 8) (selected q check18))).append
              ((skip_packet (Blocks.order 8) (selected q check19)).append
                (skip_packet (Blocks.order 8) check20)))).append
          ((((skip_packet (Blocks.order 8) (selected q check21)).append
                (skip_packet (Blocks.order 8) check22)).append
              ((skip_packet (Blocks.order 8) (selected q check23)).append
                (skip_packet (Blocks.order 8) check24))).append
            (((skip_packet (Blocks.order 8) (selected q check25)).append
                (skip_packet (Blocks.order 8) check26)).append
              ((skip_packet (Blocks.order 8) (selected q check27)).append
                (skip_packet (Blocks.order 8) check28)))))).append
      (((((skip_packet (Blocks.order 8) (selected q check29)).append
              ((skip_packet (Blocks.order 8) check30).append
                (skip_packet (Blocks.order 8) check31))).append
            (((skip_packet (Blocks.order 8) check32).append
                (skip_packet (Blocks.order 8) (selected q check33))).append
              ((skip_packet (Blocks.order 8) check34).append
                (skip_packet (Blocks.order 8) check35)))).append
          ((((skip_packet (Blocks.order 8) (selected q check36)).append
                (skip_packet (Blocks.order 8) check37)).append
              ((skip_packet (Blocks.order 8) (selected q check38)).append
                (skip_packet (Blocks.order 8) check39))).append
            (((skip_packet (Blocks.order 8) (selected q check40)).append
                (skip_packet (Blocks.order 8) check41)).append
              ((skip_packet (Blocks.order 8) (selected q check42)).append
                (skip_packet (Blocks.order 8) (selected q check43)))))).append
        ((((skip_packet (Blocks.order 8) (selected q check44)).append
              ((skip_packet (Blocks.order 8) check45).append
                (skip_packet (Blocks.order 8) (selected q check46)))).append
            (((skip_packet (Blocks.order 8) check47).append
                (skip_packet (Blocks.order 8) (selected q check48))).append
              ((skip_packet (Blocks.order 8) check49).append
                (skip_packet (Blocks.order 8) (selected q check50))))).append
          ((((skip_packet (Blocks.order 8) check51).append
                (skip_packet (Blocks.order 8) (selected q check52))).append
              ((skip_packet (Blocks.order 8) check53).append
                (skip_packet (Blocks.order 8) (selected q check54)))).append
            (((skip_packet (Blocks.order 8) check55).append
                (skip_packet (Blocks.order 8) (selected q check56))).append
              ((skip_packet (Blocks.order 8) check57).append
                (skip_packet (Blocks.order 8) check58))))))).append
    ((((((skip_packet (Blocks.order 8) (selected q check59)).append
              ((skip_packet (Blocks.order 8) check60).append
                (skip_packet (Blocks.order 8) (selected q check61)))).append
            (((skip_packet (Blocks.order 8) check62).append
                (skip_packet (Blocks.order 8) (selected q check63))).append
              ((skip_packet (Blocks.order 8) check64).append
                (skip_packet (Blocks.order 8) check65)))).append
          ((((skip_packet (Blocks.order 8) (selected q check66)).append
                (skip_packet (Blocks.order 8) check67)).append
              ((skip_packet (Blocks.order 8) (selected q check68)).append
                (skip_packet (Blocks.order 8) check69))).append
            (((skip_packet (Blocks.order 8) (selected q check70)).append
                (skip_packet (Blocks.order 8) check71)).append
              ((skip_packet (Blocks.order 8) check72).append
                (skip_packet (Blocks.order 8) check73))))).append
        ((((skip_packet (Blocks.order 8) (selected q check74)).append
              ((skip_packet (Blocks.order 8) check75).append
                (skip_packet (Blocks.order 8) (selected q check76)))).append
            (((skip_packet (Blocks.order 8) check77).append
                (skip_packet (Blocks.order 8) (selected q check78))).append
              ((skip_packet (Blocks.order 8) check79).append
                (skip_packet (Blocks.order 8) check80)))).append
          ((((skip_packet (Blocks.order 8) check81).append
                (skip_packet (Blocks.order 8) check82)).append
              ((skip_packet (Blocks.order 8) (selected q check83)).append
                (skip_packet (Blocks.order 8) check84))).append
            (((project (u:=59) (Blocks.order 8) q check85 (by decide +kernel)).append
                (skip_packet (Blocks.order 8) check86)).append
              ((project (u:=158) (Blocks.order 8) q check87 (by decide +kernel)).append
                (skip_packet (Blocks.order 8) check88)))))).append
      (((((project (u:=222) (Blocks.order 8) q check89 (by decide +kernel)).append
              ((project (u:=143) (Blocks.order 8) q check90 (by decide +kernel)).append
                (project (u:=130) (Blocks.order 8) q check91 (by decide +kernel)))).append
            (((project (u:=291) (Blocks.order 8) q check92 (by decide +kernel)).append
                (project (u:=274) (Blocks.order 8) q check93 (by decide +kernel))).append
              ((project (u:=139) (Blocks.order 8) q check94 (by decide +kernel)).append
                (skip_packet (Blocks.order 8) (selected q check95))))).append
          ((((project (u:=173) (Blocks.order 8) q check96 (by decide +kernel)).append
                (project (u:=246) (Blocks.order 8) q check97 (by decide +kernel))).append
              ((skip_packet (Blocks.order 8) (selected q check98)).append
                (skip_packet (Blocks.order 8) (selected q check99)))).append
            (((project (u:=169) (Blocks.order 8) q check100 (by decide +kernel)).append
                (skip_packet (Blocks.order 8) (selected q check101))).append
              ((project (u:=339) (Blocks.order 8) q check102 (by decide +kernel)).append
                (project (u:=142) (Blocks.order 8) q check103 (by decide +kernel)))))).append
        ((((skip_packet (Blocks.order 8) (selected q check104)).append
              ((skip_packet (Blocks.order 8) (selected q check105)).append
                (skip_packet (Blocks.order 8) (selected q check106)))).append
            (((skip_packet (Blocks.order 8) (selected q check107)).append
                (project (u:=167) (Blocks.order 8) q check108 (by decide +kernel))).append
              ((skip_packet (Blocks.order 8) (selected q check109)).append
                (skip_packet (Blocks.order 8) (selected q check110))))).append
          ((((project (u:=228) (Blocks.order 8) q check111 (by decide +kernel)).append
                (skip_packet (Blocks.order 8) (selected q check112))).append
              ((project (u:=190) (Blocks.order 8) q check113 (by decide +kernel)).append
                (project (u:=147) (Blocks.order 8) q check114 (by decide +kernel)))).append
            (((project (u:=167) (Blocks.order 8) q check115 (by decide +kernel)).append
                (project (u:=385) (Blocks.order 8) q check116 (by decide +kernel))).append
              ((project (u:=402) (Blocks.order 8) q check117 (by decide +kernel)).append
                (project (u:=103) (Blocks.order 8) q check118 (by decide +kernel))))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater1

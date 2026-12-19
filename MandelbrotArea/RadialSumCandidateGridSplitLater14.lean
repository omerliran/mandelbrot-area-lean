module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater14

/-!
# Individual orders in the later range, group 14
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater14
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793)
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511) 1099647 := by
  have q := later_sound
  exact (((((project (u:=8649) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=7393) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=102187) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=6746) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=221) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=7189) (Blocks.order 3) q check5 (by decide +kernel)).append
            ((project (u:=2352) (Blocks.order 3) q check6 (by decide +kernel)).append
              (project (u:=69687) (Blocks.order 3) q check7 (by decide +kernel)))).append
          ((project (u:=4611) (Blocks.order 3) q check8 (by decide +kernel)).append
            ((project (u:=2153) (Blocks.order 3) q check9 (by decide +kernel)).append
              (project (u:=23794) (Blocks.order 3) q check10 (by decide +kernel)))))).append
      ((((project (u:=2881) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=25580) (Blocks.order 3) q check12 (by decide +kernel))).append
          ((project (u:=3159) (Blocks.order 3) q check13 (by decide +kernel)).append
            ((project (u:=18504) (Blocks.order 3) q check14 (by decide +kernel)).append
              (project (u:=18571) (Blocks.order 3) q check15 (by decide +kernel))))).append
        (((project (u:=2245) (Blocks.order 3) q check16 (by decide +kernel)).append
            ((project (u:=7983) (Blocks.order 3) q check17 (by decide +kernel)).append
              (project (u:=13289) (Blocks.order 3) q check18 (by decide +kernel)))).append
          ((project (u:=7485) (Blocks.order 3) q check19 (by decide +kernel)).append
            ((project (u:=8115) (Blocks.order 3) q check20 (by decide +kernel)).append
              (project (u:=8930) (Blocks.order 3) q check21 (by decide +kernel))))))).append
    (((((project (u:=3037) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=163) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=7912) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=1577) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=1013) (Blocks.order 3) q check26 (by decide +kernel))))).append
        (((project (u:=7553) (Blocks.order 3) q check27 (by decide +kernel)).append
            ((project (u:=5279) (Blocks.order 3) q check28 (by decide +kernel)).append
              (project (u:=467393) (Blocks.order 3) q check29 (by decide +kernel)))).append
          ((project (u:=11753) (Blocks.order 3) q check30 (by decide +kernel)).append
            ((project (u:=6802) (Blocks.order 3) q check31 (by decide +kernel)).append
              (project (u:=1613) (Blocks.order 3) q check32 (by decide +kernel)))))).append
      ((((project (u:=2121) (Blocks.order 3) q check33 (by decide +kernel)).append
            (project (u:=8200) (Blocks.order 3) q check34 (by decide +kernel))).append
          ((project (u:=32965) (Blocks.order 3) q check35 (by decide +kernel)).append
            ((project (u:=6117) (Blocks.order 3) q check36 (by decide +kernel)).append
              (project (u:=8703) (Blocks.order 3) q check37 (by decide +kernel))))).append
        (((project (u:=22001) (Blocks.order 3) q check38 (by decide +kernel)).append
            ((project (u:=125587) (Blocks.order 3) q check39 (by decide +kernel)).append
              (project (u:=841) (Blocks.order 3) q check40 (by decide +kernel)))).append
          ((project (u:=2581) (Blocks.order 3) q check41 (by decide +kernel)).append
            ((project (u:=22814) (Blocks.order 3) q check42 (by decide +kernel)).append
              (project (u:=1898) (Blocks.order 3) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793)
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511) 332559 := by
  have q := later_sound
  exact (((((project (u:=7903) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1109) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=455) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=6025) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=77) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=802) (Blocks.order 4) q check5 (by decide +kernel)).append
            ((project (u:=3356) (Blocks.order 4) q check6 (by decide +kernel)).append
              (project (u:=4286) (Blocks.order 4) q check7 (by decide +kernel)))).append
          ((project (u:=3234) (Blocks.order 4) q check8 (by decide +kernel)).append
            ((project (u:=31943) (Blocks.order 4) q check9 (by decide +kernel)).append
              (project (u:=1485) (Blocks.order 4) q check10 (by decide +kernel)))))).append
      ((((project (u:=4436) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=2745) (Blocks.order 4) q check12 (by decide +kernel))).append
          ((project (u:=2794) (Blocks.order 4) q check13 (by decide +kernel)).append
            ((project (u:=944) (Blocks.order 4) q check14 (by decide +kernel)).append
              (project (u:=2550) (Blocks.order 4) q check15 (by decide +kernel))))).append
        (((project (u:=8641) (Blocks.order 4) q check16 (by decide +kernel)).append
            ((project (u:=1325) (Blocks.order 4) q check17 (by decide +kernel)).append
              (project (u:=1580) (Blocks.order 4) q check18 (by decide +kernel)))).append
          ((project (u:=1048) (Blocks.order 4) q check19 (by decide +kernel)).append
            ((project (u:=4448) (Blocks.order 4) q check20 (by decide +kernel)).append
              (project (u:=2021) (Blocks.order 4) q check21 (by decide +kernel))))))).append
    (((((project (u:=4123) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=568) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=138) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=587) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=24116) (Blocks.order 4) q check26 (by decide +kernel))))).append
        (((project (u:=148) (Blocks.order 4) q check27 (by decide +kernel)).append
            ((project (u:=3818) (Blocks.order 4) q check28 (by decide +kernel)).append
              (project (u:=3182) (Blocks.order 4) q check29 (by decide +kernel)))).append
          ((project (u:=1043) (Blocks.order 4) q check30 (by decide +kernel)).append
            ((project (u:=2470) (Blocks.order 4) q check31 (by decide +kernel)).append
              (project (u:=536) (Blocks.order 4) q check32 (by decide +kernel)))))).append
      ((((project (u:=11171) (Blocks.order 4) q check33 (by decide +kernel)).append
            (project (u:=163068) (Blocks.order 4) q check34 (by decide +kernel))).append
          ((project (u:=11342) (Blocks.order 4) q check35 (by decide +kernel)).append
            ((project (u:=763) (Blocks.order 4) q check36 (by decide +kernel)).append
              (project (u:=328) (Blocks.order 4) q check37 (by decide +kernel))))).append
        (((project (u:=1135) (Blocks.order 4) q check38 (by decide +kernel)).append
            ((project (u:=1342) (Blocks.order 4) q check39 (by decide +kernel)).append
              (project (u:=8157) (Blocks.order 4) q check40 (by decide +kernel)))).append
          ((project (u:=94) (Blocks.order 4) q check41 (by decide +kernel)).append
            ((project (u:=514) (Blocks.order 4) q check42 (by decide +kernel)).append
              (project (u:=709) (Blocks.order 4) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793)
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511) 1121879 := by
  have q := later_sound
  exact (((((project (u:=929) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=482) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=765) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=265) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=22) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 5) (selected q check5)).append
            ((project (u:=922) (Blocks.order 5) q check6 (by decide +kernel)).append
              (project (u:=841) (Blocks.order 5) q check7 (by decide +kernel)))).append
          ((project (u:=759) (Blocks.order 5) q check8 (by decide +kernel)).append
            ((project (u:=2987) (Blocks.order 5) q check9 (by decide +kernel)).append
              (project (u:=551) (Blocks.order 5) q check10 (by decide +kernel)))))).append
      ((((project (u:=601) (Blocks.order 5) q check11 (by decide +kernel)).append
            (project (u:=681) (Blocks.order 5) q check12 (by decide +kernel))).append
          ((project (u:=392) (Blocks.order 5) q check13 (by decide +kernel)).append
            ((project (u:=15262) (Blocks.order 5) q check14 (by decide +kernel)).append
              (project (u:=212) (Blocks.order 5) q check15 (by decide +kernel))))).append
        (((project (u:=785) (Blocks.order 5) q check16 (by decide +kernel)).append
            ((project (u:=345) (Blocks.order 5) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check18)))).append
          ((skip_packet (Blocks.order 5) (selected q check19)).append
            ((project (u:=353) (Blocks.order 5) q check20 (by decide +kernel)).append
              (project (u:=2129) (Blocks.order 5) q check21 (by decide +kernel))))))).append
    (((((project (u:=820) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=14497) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=4562) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=24078) (Blocks.order 5) q check25 (by decide +kernel)).append
              (project (u:=1005429) (Blocks.order 5) q check26 (by decide +kernel))))).append
        (((project (u:=1645) (Blocks.order 5) q check27 (by decide +kernel)).append
            ((project (u:=4356) (Blocks.order 5) q check28 (by decide +kernel)).append
              (project (u:=9273) (Blocks.order 5) q check29 (by decide +kernel)))).append
          ((project (u:=1061) (Blocks.order 5) q check30 (by decide +kernel)).append
            ((project (u:=1478) (Blocks.order 5) q check31 (by decide +kernel)).append
              (project (u:=76) (Blocks.order 5) q check32 (by decide +kernel)))))).append
      ((((project (u:=743) (Blocks.order 5) q check33 (by decide +kernel)).append
            (project (u:=195) (Blocks.order 5) q check34 (by decide +kernel))).append
          ((project (u:=155) (Blocks.order 5) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check36)).append
              (project (u:=181) (Blocks.order 5) q check37 (by decide +kernel))))).append
        (((project (u:=696) (Blocks.order 5) q check38 (by decide +kernel)).append
            ((project (u:=707) (Blocks.order 5) q check39 (by decide +kernel)).append
              (project (u:=161) (Blocks.order 5) q check40 (by decide +kernel)))).append
          ((project (u:=12050) (Blocks.order 5) q check41 (by decide +kernel)).append
            ((project (u:=9875) (Blocks.order 5) q check42 (by decide +kernel)).append
              (project (u:=558) (Blocks.order 5) q check43 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793)
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511) 150404 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 6) (selected q check0)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=127) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=75993) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=485) (Blocks.order 6) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check6)).append
              (project (u:=40) (Blocks.order 6) q check7 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check8)).append
            ((project (u:=414) (Blocks.order 6) q check9 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check10)))))).append
      ((((project (u:=23) (Blocks.order 6) q check11 (by decide +kernel)).append
            (project (u:=16) (Blocks.order 6) q check12 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check13)).append
            ((project (u:=1372) (Blocks.order 6) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check15))))).append
        (((project (u:=125) (Blocks.order 6) q check16 (by decide +kernel)).append
            ((project (u:=56) (Blocks.order 6) q check17 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check18)))).append
          ((skip_packet (Blocks.order 6) (selected q check19)).append
            ((skip_packet (Blocks.order 6) (selected q check20)).append
              (project (u:=203) (Blocks.order 6) q check21 (by decide +kernel))))))).append
    (((((project (u:=1434) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=58879) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((project (u:=204) (Blocks.order 6) q check24 (by decide +kernel)).append
            ((project (u:=1466) (Blocks.order 6) q check25 (by decide +kernel)).append
              (project (u:=1077) (Blocks.order 6) q check26 (by decide +kernel))))).append
        (((project (u:=361) (Blocks.order 6) q check27 (by decide +kernel)).append
            ((project (u:=1485) (Blocks.order 6) q check28 (by decide +kernel)).append
              (project (u:=910) (Blocks.order 6) q check29 (by decide +kernel)))).append
          ((project (u:=671) (Blocks.order 6) q check30 (by decide +kernel)).append
            ((project (u:=177) (Blocks.order 6) q check31 (by decide +kernel)).append
              (project (u:=131) (Blocks.order 6) q check32 (by decide +kernel)))))).append
      ((((project (u:=119) (Blocks.order 6) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check34))).append
          ((project (u:=1721) (Blocks.order 6) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check36)).append
              (project (u:=695) (Blocks.order 6) q check37 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check38)).append
            ((project (u:=130) (Blocks.order 6) q check39 (by decide +kernel)).append
              (project (u:=586) (Blocks.order 6) q check40 (by decide +kernel)))).append
          ((project (u:=521) (Blocks.order 6) q check41 (by decide +kernel)).append
            ((project (u:=983) (Blocks.order 6) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793)
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511) 28859 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=30) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (project (u:=6838) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((project (u:=150) (Blocks.order 7) q check5 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check6)).append
              (skip_packet (Blocks.order 7) (selected q check7)))).append
          ((project (u:=55) (Blocks.order 7) q check8 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check9)).append
              (skip_packet (Blocks.order 7) (selected q check10)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check11)).append
            (skip_packet (Blocks.order 7) (selected q check12))).append
          ((skip_packet (Blocks.order 7) (selected q check13)).append
            ((project (u:=148) (Blocks.order 7) q check14 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check15))))).append
        (((skip_packet (Blocks.order 7) (selected q check16)).append
            ((skip_packet (Blocks.order 7) (selected q check17)).append
              (skip_packet (Blocks.order 7) (selected q check18)))).append
          ((project (u:=4820) (Blocks.order 7) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check20)).append
              (skip_packet (Blocks.order 7) (selected q check21))))))).append
    (((((project (u:=2828) (Blocks.order 7) q check22 (by decide +kernel)).append
            (project (u:=240) (Blocks.order 7) q check23 (by decide +kernel))).append
          ((project (u:=305) (Blocks.order 7) q check24 (by decide +kernel)).append
            ((project (u:=88) (Blocks.order 7) q check25 (by decide +kernel)).append
              (project (u:=7721) (Blocks.order 7) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check27)).append
            ((project (u:=38) (Blocks.order 7) q check28 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check29)))).append
          ((skip_packet (Blocks.order 7) (selected q check30)).append
            ((skip_packet (Blocks.order 7) (selected q check31)).append
              (project (u:=118) (Blocks.order 7) q check32 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check33)).append
            (project (u:=83) (Blocks.order 7) q check34 (by decide +kernel))).append
          ((project (u:=55) (Blocks.order 7) q check35 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check36)).append
              (skip_packet (Blocks.order 7) (selected q check37))))).append
        (((project (u:=62) (Blocks.order 7) q check38 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check39)).append
              (project (u:=5109) (Blocks.order 7) q check40 (by decide +kernel)))).append
          ((project (u:=62) (Blocks.order 7) q check41 (by decide +kernel)).append
            ((project (u:=109) (Blocks.order 7) q check42 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check43)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-2249652100801699114081907923517687565880345769707414674590515824786757775901825787406849803031793)
      (-2166235128728371614260655311268878811783488060481573293315618750403769699859194664794979957231511) 4717 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (project (u:=958) (Blocks.order 8) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            ((skip_packet (Blocks.order 8) (selected q check6)).append
              (skip_packet (Blocks.order 8) (selected q check7)))).append
          ((skip_packet (Blocks.order 8) (selected q check8)).append
            ((skip_packet (Blocks.order 8) (selected q check9)).append
              (skip_packet (Blocks.order 8) (selected q check10)))))).append
      ((((project (u:=266) (Blocks.order 8) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check12))).append
          ((skip_packet (Blocks.order 8) (selected q check13)).append
            ((skip_packet (Blocks.order 8) (selected q check14)).append
              (skip_packet (Blocks.order 8) (selected q check15))))).append
        (((skip_packet (Blocks.order 8) (selected q check16)).append
            ((skip_packet (Blocks.order 8) (selected q check17)).append
              (skip_packet (Blocks.order 8) (selected q check18)))).append
          ((project (u:=443) (Blocks.order 8) q check19 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check20)).append
              (skip_packet (Blocks.order 8) (selected q check21))))))).append
    (((((project (u:=130) (Blocks.order 8) q check22 (by decide +kernel)).append
            (project (u:=413) (Blocks.order 8) q check23 (by decide +kernel))).append
          ((project (u:=535) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (project (u:=417) (Blocks.order 8) q check26 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 8) (selected q check27)).append
            ((skip_packet (Blocks.order 8) (selected q check28)).append
              (project (u:=213) (Blocks.order 8) q check29 (by decide +kernel)))).append
          ((project (u:=281) (Blocks.order 8) q check30 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check31)).append
              (skip_packet (Blocks.order 8) (selected q check32)))))).append
      ((((project (u:=325) (Blocks.order 8) q check33 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check34))).append
          ((skip_packet (Blocks.order 8) (selected q check35)).append
            ((skip_packet (Blocks.order 8) (selected q check36)).append
              (skip_packet (Blocks.order 8) (selected q check37))))).append
        (((skip_packet (Blocks.order 8) (selected q check38)).append
            ((project (u:=427) (Blocks.order 8) q check39 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check40)))).append
          ((project (u:=309) (Blocks.order 8) q check41 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check42)).append
              (skip_packet (Blocks.order 8) (selected q check43)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater14

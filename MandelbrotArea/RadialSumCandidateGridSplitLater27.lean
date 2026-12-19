module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater27

/-!
# Individual orders in the later range, group 27
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater27
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590)
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751) 637912 := by
  have q := later_sound
  exact (((((project (u:=2653) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=733) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=3005) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=147) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1714) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=1075) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=571) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=120040) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=1357) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=107) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=1041) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=428) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=3362) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=1742) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=59) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 3) (selected q check15)).append
            ((project (u:=2118) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=83758) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=1436) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=2590) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=2028) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=3874) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=4668) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=7658) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=3877) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=7071) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=9272) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=6715) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=143248) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=2273) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=7314) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=3730) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=13717) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=4051) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=117921) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=9674) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=5046) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=2052) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=3468) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=43751) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=1697) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=3530) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=3341) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590)
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751) 477837 := by
  have q := later_sound
  exact (((((project (u:=33166) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=3648) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1120) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=4941) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=249860) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1211) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=3852) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=2933) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=24261) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=3348) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=659) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=4390) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=33209) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=2103) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=1787) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=10570) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=7606) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=4407) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=342) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=4533) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=9627) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=629) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=504) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=763) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=311) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=592) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=8489) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=1580) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=11140) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=1133) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=718) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=364) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=1732) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=2023) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=6683) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=2207) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=691) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=9372) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=3512) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=1067) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=7320) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=8641) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=793) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590)
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751) 82665 := by
  have q := later_sound
  exact (((((project (u:=2254) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=863) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=11613) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=742) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=14504) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=833) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=630) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=3783) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=2225) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=628) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=631) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=923) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=458) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=1913) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=12600) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=1959) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=1444) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=957) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=1059) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=3218) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=819) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 5) (selected q check21)).append
            (skip_packet (Blocks.order 5) (selected q check22))).append
          ((project (u:=482) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=548) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=317) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=787) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=532) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=607) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=455) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=474) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=497) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=524) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=621) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=833) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=207) (Blocks.order 5) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check36))))).append
        (((project (u:=2574) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=647) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=905) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=5877) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=987) (Blocks.order 5) q check41 (by decide +kernel)).append
              (project (u:=735) (Blocks.order 5) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590)
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751) 78424 := by
  have q := later_sound
  exact (((((project (u:=133) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((project (u:=1884) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((project (u:=116) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=2482) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (project (u:=724) (Blocks.order 6) q check6 (by decide +kernel))).append
          ((project (u:=259) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((project (u:=685) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=134) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=67030) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=673) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((project (u:=123) (Blocks.order 6) q check12 (by decide +kernel)).append
            ((project (u:=138) (Blocks.order 6) q check13 (by decide +kernel)).append
              (project (u:=830) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=778) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check16)).append
              (skip_packet (Blocks.order 6) (selected q check17)))).append
          ((skip_packet (Blocks.order 6) (selected q check18)).append
            ((skip_packet (Blocks.order 6) (selected q check19)).append
              (project (u:=618) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check21)).append
            (skip_packet (Blocks.order 6) (selected q check22))).append
          ((skip_packet (Blocks.order 6) (selected q check23)).append
            ((skip_packet (Blocks.order 6) (selected q check24)).append
              (project (u:=177) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check26)).append
            ((skip_packet (Blocks.order 6) (selected q check27)).append
              (skip_packet (Blocks.order 6) (selected q check28)))).append
          ((skip_packet (Blocks.order 6) (selected q check29)).append
            ((skip_packet (Blocks.order 6) (selected q check30)).append
              (skip_packet (Blocks.order 6) (selected q check31)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check32)).append
            (project (u:=874) (Blocks.order 6) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check34)).append
            ((skip_packet (Blocks.order 6) (selected q check35)).append
              (skip_packet (Blocks.order 6) (selected q check36))))).append
        (((project (u:=186) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check38)).append
              (project (u:=142) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=438) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check41)).append
              (skip_packet (Blocks.order 6) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590)
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751) 21632 := by
  have q := later_sound
  exact (((((project (u:=6058) (Blocks.order 7) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((project (u:=118) (Blocks.order 7) q check2 (by decide +kernel)).append
            ((project (u:=143) (Blocks.order 7) q check3 (by decide +kernel)).append
              (project (u:=380) (Blocks.order 7) q check4 (by decide +kernel))))).append
        (((project (u:=3531) (Blocks.order 7) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((project (u:=71) (Blocks.order 7) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check8)).append
              (project (u:=64) (Blocks.order 7) q check9 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (project (u:=3473) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((project (u:=62) (Blocks.order 7) q check12 (by decide +kernel)).append
            ((project (u:=57) (Blocks.order 7) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check14))))).append
        (((project (u:=3568) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (skip_packet (Blocks.order 7) (selected q check17)))).append
          ((skip_packet (Blocks.order 7) (selected q check18)).append
            ((project (u:=23) (Blocks.order 7) q check19 (by decide +kernel)).append
              (project (u:=34) (Blocks.order 7) q check20 (by decide +kernel))))))).append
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
              (skip_packet (Blocks.order 7) (selected q check31)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check32)).append
            (project (u:=80) (Blocks.order 7) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check34)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (skip_packet (Blocks.order 7) (selected q check36))))).append
        (((skip_packet (Blocks.order 7) (selected q check37)).append
            ((skip_packet (Blocks.order 7) (selected q check38)).append
              (skip_packet (Blocks.order 7) (selected q check39)))).append
          ((skip_packet (Blocks.order 7) (selected q check40)).append
            ((project (u:=3970) (Blocks.order 7) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1373448566522108321758716608754987178935188219579756254274951256607312784300645671822545831217590)
      (-1299518391986470131473309208616471553758337927213840535735659475454045332641551057951370652363751) 3486 := by
  have q := later_sound
  exact (((((project (u:=458) (Blocks.order 8) q check0 (by decide +kernel)).append
            (project (u:=292) (Blocks.order 8) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((project (u:=543) (Blocks.order 8) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check6))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (project (u:=218) (Blocks.order 8) q check9 (by decide +kernel)))))).append
      ((((project (u:=322) (Blocks.order 8) q check10 (by decide +kernel)).append
            (project (u:=363) (Blocks.order 8) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check12)).append
            ((project (u:=302) (Blocks.order 8) q check13 (by decide +kernel)).append
              (project (u:=221) (Blocks.order 8) q check14 (by decide +kernel))))).append
        (((project (u:=195) (Blocks.order 8) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17)))).append
          ((skip_packet (Blocks.order 8) (selected q check18)).append
            ((skip_packet (Blocks.order 8) (selected q check19)).append
              (skip_packet (Blocks.order 8) (selected q check20))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check21)).append
            (skip_packet (Blocks.order 8) (selected q check22))).append
          ((skip_packet (Blocks.order 8) (selected q check23)).append
            ((skip_packet (Blocks.order 8) (selected q check24)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            ((skip_packet (Blocks.order 8) (selected q check27)).append
              (skip_packet (Blocks.order 8) (selected q check28)))).append
          ((project (u:=291) (Blocks.order 8) q check29 (by decide +kernel)).append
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
            ((project (u:=281) (Blocks.order 8) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 8) (selected q check42)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater27

module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater61

/-!
# Individual orders in the later range, group 61
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater61
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384 2372964 := by
  have q := later_sound
  exact (((((project (u:=34937) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=24633) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=9110) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=3842) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=14029) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=5507) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=18662) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=7683) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=9263) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=2788) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=2169) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=6619) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=32174) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=93626) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=20910) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=3689) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=5197) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=11073) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=2944) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=618718) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=2588) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=10655) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=3879) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=2675) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=28697) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=2969) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=943755) (Blocks.order 3) q check26 (by decide +kernel)).append
            ((project (u:=3135) (Blocks.order 3) q check27 (by decide +kernel)).append
              (project (u:=17104) (Blocks.order 3) q check28 (by decide +kernel)))).append
          ((project (u:=4347) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=10240) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=192848) (Blocks.order 3) q check31 (by decide +kernel)))))).append
      ((((project (u:=4017) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=4250) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=9645) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=18447) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=12767) (Blocks.order 3) q check36 (by decide +kernel))))).append
        (((project (u:=2292) (Blocks.order 3) q check37 (by decide +kernel)).append
            ((project (u:=10922) (Blocks.order 3) q check38 (by decide +kernel)).append
              (project (u:=9992) (Blocks.order 3) q check39 (by decide +kernel)))).append
          ((project (u:=5285) (Blocks.order 3) q check40 (by decide +kernel)).append
            ((project (u:=142806) (Blocks.order 3) q check41 (by decide +kernel)).append
              (project (u:=2076) (Blocks.order 3) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384 323826 := by
  have q := later_sound
  exact (((((project (u:=55333) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=1667) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=3143) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=1188) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=2321) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=1707) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=1660) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=4531) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=1782) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=5475) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=13355) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=2522) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=391) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=7006) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=3213) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=1966) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=1461) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=8818) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=2457) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=31753) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=3332) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=1471) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=2850) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=2048) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=1524) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=491) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=54106) (Blocks.order 4) q check26 (by decide +kernel)).append
            ((project (u:=1379) (Blocks.order 4) q check27 (by decide +kernel)).append
              (project (u:=1249) (Blocks.order 4) q check28 (by decide +kernel)))).append
          ((project (u:=1737) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=9919) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=1331) (Blocks.order 4) q check31 (by decide +kernel)))))).append
      ((((project (u:=14611) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=2507) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=1938) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=1287) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=2593) (Blocks.order 4) q check36 (by decide +kernel))))).append
        (((project (u:=2874) (Blocks.order 4) q check37 (by decide +kernel)).append
            ((project (u:=50267) (Blocks.order 4) q check38 (by decide +kernel)).append
              (project (u:=916) (Blocks.order 4) q check39 (by decide +kernel)))).append
          ((project (u:=1468) (Blocks.order 4) q check40 (by decide +kernel)).append
            ((project (u:=1215) (Blocks.order 4) q check41 (by decide +kernel)).append
              (project (u:=10964) (Blocks.order 4) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384 61734 := by
  have q := later_sound
  exact (((((project (u:=223) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=315) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=490) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=689) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=196) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=147) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=53) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=4498) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check8)).append
              (project (u:=474) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=1352) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=5084) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=603) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=728) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=506) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=660) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=661) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=2320) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=102) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=7205) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=327) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=255) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=4475) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=2938) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=167) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=55) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=2686) (Blocks.order 5) q check26 (by decide +kernel)).append
            ((project (u:=394) (Blocks.order 5) q check27 (by decide +kernel)).append
              (project (u:=145) (Blocks.order 5) q check28 (by decide +kernel)))).append
          ((project (u:=4733) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((project (u:=4646) (Blocks.order 5) q check30 (by decide +kernel)).append
              (project (u:=1459) (Blocks.order 5) q check31 (by decide +kernel)))))).append
      ((((project (u:=1483) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=126) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check34)).append
            ((project (u:=5117) (Blocks.order 5) q check35 (by decide +kernel)).append
              (project (u:=985) (Blocks.order 5) q check36 (by decide +kernel))))).append
        (((project (u:=157) (Blocks.order 5) q check37 (by decide +kernel)).append
            ((project (u:=3921) (Blocks.order 5) q check38 (by decide +kernel)).append
              (project (u:=157) (Blocks.order 5) q check39 (by decide +kernel)))).append
          ((project (u:=564) (Blocks.order 5) q check40 (by decide +kernel)).append
            ((project (u:=638) (Blocks.order 5) q check41 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check42)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384 9086 := by
  have q := later_sound
  exact (((((project (u:=259) (Blocks.order 6) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check1))).append
          ((skip_packet (Blocks.order 6) (selected q check2)).append
            ((project (u:=119) (Blocks.order 6) q check3 (by decide +kernel)).append
              (project (u:=203) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((project (u:=348) (Blocks.order 6) q check5 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((project (u:=543) (Blocks.order 6) q check7 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check8)).append
              (skip_packet (Blocks.order 6) (selected q check9)))))).append
      ((((project (u:=110) (Blocks.order 6) q check10 (by decide +kernel)).append
            (project (u:=376) (Blocks.order 6) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check12)).append
            ((project (u:=199) (Blocks.order 6) q check13 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check14))))).append
        (((skip_packet (Blocks.order 6) (selected q check15)).append
            ((skip_packet (Blocks.order 6) (selected q check16)).append
              (project (u:=93) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((project (u:=369) (Blocks.order 6) q check18 (by decide +kernel)).append
            ((project (u:=788) (Blocks.order 6) q check19 (by decide +kernel)).append
              (project (u:=453) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((project (u:=176) (Blocks.order 6) q check21 (by decide +kernel)).append
            (project (u:=258) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((project (u:=146) (Blocks.order 6) q check23 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check24)).append
              (project (u:=592) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=523) (Blocks.order 6) q check26 (by decide +kernel)).append
            ((project (u:=383) (Blocks.order 6) q check27 (by decide +kernel)).append
              (project (u:=268) (Blocks.order 6) q check28 (by decide +kernel)))).append
          ((project (u:=249) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=246) (Blocks.order 6) q check30 (by decide +kernel)).append
              (project (u:=457) (Blocks.order 6) q check31 (by decide +kernel)))))).append
      ((((project (u:=198) (Blocks.order 6) q check32 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check33))).append
          ((project (u:=233) (Blocks.order 6) q check34 (by decide +kernel)).append
            ((project (u:=362) (Blocks.order 6) q check35 (by decide +kernel)).append
              (project (u:=58) (Blocks.order 6) q check36 (by decide +kernel))))).append
        (((project (u:=162) (Blocks.order 6) q check37 (by decide +kernel)).append
            ((project (u:=405) (Blocks.order 6) q check38 (by decide +kernel)).append
              (project (u:=46) (Blocks.order 6) q check39 (by decide +kernel)))).append
          ((project (u:=260) (Blocks.order 6) q check40 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check41)).append
              (project (u:=204) (Blocks.order 6) q check42 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384 0 := by
  exact skip_packet (Blocks.order 7) proof

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      809579412157868664721267084042605327785219617193185905441260740850848845298831045570153615805036
      853030216855986050746603183166977815882728343634037386606467484616839074812102519802089645462384 0 := by
  exact skip_packet (Blocks.order 8) proof


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater61

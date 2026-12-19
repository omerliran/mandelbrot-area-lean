module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater19

/-!
# Individual orders in the later range, group 19
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater19
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212)
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717) 3285863 := by
  have q := later_sound
  exact (((((project (u:=276) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=3482) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=11491) (Blocks.order 3) q check2 (by decide +kernel)).append
            ((project (u:=21255) (Blocks.order 3) q check3 (by decide +kernel)).append
              (project (u:=1674) (Blocks.order 3) q check4 (by decide +kernel))))).append
        (((project (u:=32033) (Blocks.order 3) q check5 (by decide +kernel)).append
            (project (u:=17530) (Blocks.order 3) q check6 (by decide +kernel))).append
          ((project (u:=131938) (Blocks.order 3) q check7 (by decide +kernel)).append
            ((project (u:=6648) (Blocks.order 3) q check8 (by decide +kernel)).append
              (project (u:=8820) (Blocks.order 3) q check9 (by decide +kernel)))))).append
      ((((project (u:=4604) (Blocks.order 3) q check10 (by decide +kernel)).append
            (project (u:=13363) (Blocks.order 3) q check11 (by decide +kernel))).append
          ((project (u:=4348) (Blocks.order 3) q check12 (by decide +kernel)).append
            ((project (u:=50659) (Blocks.order 3) q check13 (by decide +kernel)).append
              (project (u:=794) (Blocks.order 3) q check14 (by decide +kernel))))).append
        (((project (u:=8871) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=889) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=1660) (Blocks.order 3) q check17 (by decide +kernel)))).append
          ((project (u:=4145) (Blocks.order 3) q check18 (by decide +kernel)).append
            ((project (u:=7968) (Blocks.order 3) q check19 (by decide +kernel)).append
              (project (u:=38540) (Blocks.order 3) q check20 (by decide +kernel))))))).append
    (((((project (u:=1598) (Blocks.order 3) q check21 (by decide +kernel)).append
            (project (u:=2979) (Blocks.order 3) q check22 (by decide +kernel))).append
          ((project (u:=2954) (Blocks.order 3) q check23 (by decide +kernel)).append
            ((project (u:=10992) (Blocks.order 3) q check24 (by decide +kernel)).append
              (project (u:=3331) (Blocks.order 3) q check25 (by decide +kernel))))).append
        (((project (u:=2764) (Blocks.order 3) q check26 (by decide +kernel)).append
            (project (u:=35701) (Blocks.order 3) q check27 (by decide +kernel))).append
          ((project (u:=6013) (Blocks.order 3) q check28 (by decide +kernel)).append
            ((project (u:=6229) (Blocks.order 3) q check29 (by decide +kernel)).append
              (project (u:=34837) (Blocks.order 3) q check30 (by decide +kernel)))))).append
      ((((project (u:=1967) (Blocks.order 3) q check31 (by decide +kernel)).append
            (project (u:=2712725) (Blocks.order 3) q check32 (by decide +kernel))).append
          ((project (u:=4179) (Blocks.order 3) q check33 (by decide +kernel)).append
            ((project (u:=5401) (Blocks.order 3) q check34 (by decide +kernel)).append
              (project (u:=6933) (Blocks.order 3) q check35 (by decide +kernel))))).append
        (((project (u:=8082) (Blocks.order 3) q check36 (by decide +kernel)).append
            ((project (u:=22471) (Blocks.order 3) q check37 (by decide +kernel)).append
              (project (u:=1850) (Blocks.order 3) q check38 (by decide +kernel)))).append
          ((project (u:=4138) (Blocks.order 3) q check39 (by decide +kernel)).append
            ((project (u:=38837) (Blocks.order 3) q check40 (by decide +kernel)).append
              (project (u:=894) (Blocks.order 3) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212)
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717) 651887 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 4) (selected q check0)).append
            (project (u:=389) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=2578) (Blocks.order 4) q check2 (by decide +kernel)).append
            ((project (u:=3400) (Blocks.order 4) q check3 (by decide +kernel)).append
              (project (u:=5273) (Blocks.order 4) q check4 (by decide +kernel))))).append
        (((project (u:=2686) (Blocks.order 4) q check5 (by decide +kernel)).append
            (project (u:=3639) (Blocks.order 4) q check6 (by decide +kernel))).append
          ((project (u:=12949) (Blocks.order 4) q check7 (by decide +kernel)).append
            ((project (u:=633) (Blocks.order 4) q check8 (by decide +kernel)).append
              (project (u:=2253) (Blocks.order 4) q check9 (by decide +kernel)))))).append
      ((((project (u:=32626) (Blocks.order 4) q check10 (by decide +kernel)).append
            (project (u:=1552) (Blocks.order 4) q check11 (by decide +kernel))).append
          ((project (u:=4275) (Blocks.order 4) q check12 (by decide +kernel)).append
            ((project (u:=240) (Blocks.order 4) q check13 (by decide +kernel)).append
              (project (u:=1471) (Blocks.order 4) q check14 (by decide +kernel))))).append
        (((project (u:=870) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=5496) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=224854) (Blocks.order 4) q check17 (by decide +kernel)))).append
          ((project (u:=704) (Blocks.order 4) q check18 (by decide +kernel)).append
            ((project (u:=2898) (Blocks.order 4) q check19 (by decide +kernel)).append
              (project (u:=5592) (Blocks.order 4) q check20 (by decide +kernel))))))).append
    (((((project (u:=2998) (Blocks.order 4) q check21 (by decide +kernel)).append
            (project (u:=806) (Blocks.order 4) q check22 (by decide +kernel))).append
          ((project (u:=2681) (Blocks.order 4) q check23 (by decide +kernel)).append
            ((project (u:=4483) (Blocks.order 4) q check24 (by decide +kernel)).append
              (project (u:=363) (Blocks.order 4) q check25 (by decide +kernel))))).append
        (((project (u:=798) (Blocks.order 4) q check26 (by decide +kernel)).append
            (project (u:=2209) (Blocks.order 4) q check27 (by decide +kernel))).append
          ((project (u:=2932) (Blocks.order 4) q check28 (by decide +kernel)).append
            ((project (u:=8684) (Blocks.order 4) q check29 (by decide +kernel)).append
              (project (u:=2634) (Blocks.order 4) q check30 (by decide +kernel)))))).append
      ((((project (u:=1164) (Blocks.order 4) q check31 (by decide +kernel)).append
            (project (u:=784) (Blocks.order 4) q check32 (by decide +kernel))).append
          ((project (u:=144658) (Blocks.order 4) q check33 (by decide +kernel)).append
            ((project (u:=598) (Blocks.order 4) q check34 (by decide +kernel)).append
              (project (u:=5141) (Blocks.order 4) q check35 (by decide +kernel))))).append
        (((project (u:=290) (Blocks.order 4) q check36 (by decide +kernel)).append
            ((project (u:=1315) (Blocks.order 4) q check37 (by decide +kernel)).append
              (project (u:=4247) (Blocks.order 4) q check38 (by decide +kernel)))).append
          ((project (u:=143101) (Blocks.order 4) q check39 (by decide +kernel)).append
            ((project (u:=745) (Blocks.order 4) q check40 (by decide +kernel)).append
              (project (u:=6878) (Blocks.order 4) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212)
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717) 145603 := by
  have q := later_sound
  exact (((((project (u:=6431) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=16667) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=52) (Blocks.order 5) q check2 (by decide +kernel)).append
            ((project (u:=587) (Blocks.order 5) q check3 (by decide +kernel)).append
              (project (u:=635) (Blocks.order 5) q check4 (by decide +kernel))))).append
        (((project (u:=614) (Blocks.order 5) q check5 (by decide +kernel)).append
            (project (u:=587) (Blocks.order 5) q check6 (by decide +kernel))).append
          ((project (u:=459) (Blocks.order 5) q check7 (by decide +kernel)).append
            ((project (u:=4626) (Blocks.order 5) q check8 (by decide +kernel)).append
              (project (u:=177) (Blocks.order 5) q check9 (by decide +kernel)))))).append
      ((((project (u:=3285) (Blocks.order 5) q check10 (by decide +kernel)).append
            (project (u:=38) (Blocks.order 5) q check11 (by decide +kernel))).append
          ((project (u:=756) (Blocks.order 5) q check12 (by decide +kernel)).append
            ((project (u:=330) (Blocks.order 5) q check13 (by decide +kernel)).append
              (project (u:=13267) (Blocks.order 5) q check14 (by decide +kernel))))).append
        (((project (u:=12898) (Blocks.order 5) q check15 (by decide +kernel)).append
            ((project (u:=143) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=508) (Blocks.order 5) q check17 (by decide +kernel)))).append
          ((project (u:=151) (Blocks.order 5) q check18 (by decide +kernel)).append
            ((project (u:=518) (Blocks.order 5) q check19 (by decide +kernel)).append
              (project (u:=1298) (Blocks.order 5) q check20 (by decide +kernel))))))).append
    (((((project (u:=525) (Blocks.order 5) q check21 (by decide +kernel)).append
            (project (u:=413) (Blocks.order 5) q check22 (by decide +kernel))).append
          ((project (u:=14767) (Blocks.order 5) q check23 (by decide +kernel)).append
            ((project (u:=88) (Blocks.order 5) q check24 (by decide +kernel)).append
              (project (u:=10242) (Blocks.order 5) q check25 (by decide +kernel))))).append
        (((project (u:=2206) (Blocks.order 5) q check26 (by decide +kernel)).append
            (project (u:=350) (Blocks.order 5) q check27 (by decide +kernel))).append
          ((project (u:=138) (Blocks.order 5) q check28 (by decide +kernel)).append
            ((project (u:=12096) (Blocks.order 5) q check29 (by decide +kernel)).append
              (project (u:=2577) (Blocks.order 5) q check30 (by decide +kernel)))))).append
      ((((project (u:=275) (Blocks.order 5) q check31 (by decide +kernel)).append
            (project (u:=247) (Blocks.order 5) q check32 (by decide +kernel))).append
          ((project (u:=533) (Blocks.order 5) q check33 (by decide +kernel)).append
            ((project (u:=111) (Blocks.order 5) q check34 (by decide +kernel)).append
              (project (u:=7616) (Blocks.order 5) q check35 (by decide +kernel))))).append
        (((project (u:=418) (Blocks.order 5) q check36 (by decide +kernel)).append
            ((project (u:=9477) (Blocks.order 5) q check37 (by decide +kernel)).append
              (project (u:=11322) (Blocks.order 5) q check38 (by decide +kernel)))).append
          ((project (u:=439) (Blocks.order 5) q check39 (by decide +kernel)).append
            ((project (u:=7158) (Blocks.order 5) q check40 (by decide +kernel)).append
              (project (u:=578) (Blocks.order 5) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212)
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717) 25083 := by
  have q := later_sound
  exact (((((project (u:=2106) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=959) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=58) (Blocks.order 6) q check2 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check3)).append
              (project (u:=106) (Blocks.order 6) q check4 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check5)).append
            (skip_packet (Blocks.order 6) (selected q check6))).append
          ((skip_packet (Blocks.order 6) (selected q check7)).append
            ((project (u:=1832) (Blocks.order 6) q check8 (by decide +kernel)).append
              (project (u:=113) (Blocks.order 6) q check9 (by decide +kernel)))))).append
      ((((project (u:=313) (Blocks.order 6) q check10 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check11))).append
          ((skip_packet (Blocks.order 6) (selected q check12)).append
            ((skip_packet (Blocks.order 6) (selected q check13)).append
              (project (u:=1789) (Blocks.order 6) q check14 (by decide +kernel))))).append
        (((project (u:=626) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((project (u:=778) (Blocks.order 6) q check16 (by decide +kernel)).append
              (project (u:=1814) (Blocks.order 6) q check17 (by decide +kernel)))).append
          ((skip_packet (Blocks.order 6) (selected q check18)).append
            ((skip_packet (Blocks.order 6) (selected q check19)).append
              (project (u:=1087) (Blocks.order 6) q check20 (by decide +kernel))))))).append
    (((((skip_packet (Blocks.order 6) (selected q check21)).append
            (project (u:=1788) (Blocks.order 6) q check22 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check23)).append
            ((skip_packet (Blocks.order 6) (selected q check24)).append
              (project (u:=546) (Blocks.order 6) q check25 (by decide +kernel))))).append
        (((project (u:=1081) (Blocks.order 6) q check26 (by decide +kernel)).append
            (project (u:=703) (Blocks.order 6) q check27 (by decide +kernel))).append
          ((project (u:=734) (Blocks.order 6) q check28 (by decide +kernel)).append
            ((project (u:=604) (Blocks.order 6) q check29 (by decide +kernel)).append
              (project (u:=130) (Blocks.order 6) q check30 (by decide +kernel)))))).append
      ((((project (u:=133) (Blocks.order 6) q check31 (by decide +kernel)).append
            (project (u:=1814) (Blocks.order 6) q check32 (by decide +kernel))).append
          ((project (u:=861) (Blocks.order 6) q check33 (by decide +kernel)).append
            ((project (u:=652) (Blocks.order 6) q check34 (by decide +kernel)).append
              (project (u:=366) (Blocks.order 6) q check35 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 6) (selected q check36)).append
            ((project (u:=1227) (Blocks.order 6) q check37 (by decide +kernel)).append
              (project (u:=512) (Blocks.order 6) q check38 (by decide +kernel)))).append
          ((project (u:=832) (Blocks.order 6) q check39 (by decide +kernel)).append
            ((project (u:=1215) (Blocks.order 6) q check40 (by decide +kernel)).append
              (project (u:=304) (Blocks.order 6) q check41 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212)
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717) 9889 := by
  have q := later_sound
  exact (((((project (u:=4174) (Blocks.order 7) q check0 (by decide +kernel)).append
            (project (u:=49) (Blocks.order 7) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            ((skip_packet (Blocks.order 7) (selected q check3)).append
              (skip_packet (Blocks.order 7) (selected q check4))))).append
        (((skip_packet (Blocks.order 7) (selected q check5)).append
            (skip_packet (Blocks.order 7) (selected q check6))).append
          ((skip_packet (Blocks.order 7) (selected q check7)).append
            ((project (u:=77) (Blocks.order 7) q check8 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check10)).append
            (project (u:=4784) (Blocks.order 7) q check11 (by decide +kernel))).append
          ((skip_packet (Blocks.order 7) (selected q check12)).append
            ((skip_packet (Blocks.order 7) (selected q check13)).append
              (project (u:=223) (Blocks.order 7) q check14 (by decide +kernel))))).append
        (((skip_packet (Blocks.order 7) (selected q check15)).append
            ((project (u:=199) (Blocks.order 7) q check16 (by decide +kernel)).append
              (project (u:=58) (Blocks.order 7) q check17 (by decide +kernel)))).append
          ((project (u:=62) (Blocks.order 7) q check18 (by decide +kernel)).append
            ((project (u:=67) (Blocks.order 7) q check19 (by decide +kernel)).append
              (project (u:=82) (Blocks.order 7) q check20 (by decide +kernel))))))).append
    (((((project (u:=58) (Blocks.order 7) q check21 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check22))).append
          ((skip_packet (Blocks.order 7) (selected q check23)).append
            ((project (u:=56) (Blocks.order 7) q check24 (by decide +kernel)).append
              (skip_packet (Blocks.order 7) (selected q check25))))).append
        (((skip_packet (Blocks.order 7) (selected q check26)).append
            (skip_packet (Blocks.order 7) (selected q check27))).append
          ((skip_packet (Blocks.order 7) (selected q check28)).append
            ((skip_packet (Blocks.order 7) (selected q check29)).append
              (skip_packet (Blocks.order 7) (selected q check30)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check31)).append
            (skip_packet (Blocks.order 7) (selected q check32))).append
          ((skip_packet (Blocks.order 7) (selected q check33)).append
            ((skip_packet (Blocks.order 7) (selected q check34)).append
              (skip_packet (Blocks.order 7) (selected q check35))))).append
        (((skip_packet (Blocks.order 7) (selected q check36)).append
            ((skip_packet (Blocks.order 7) (selected q check37)).append
              (skip_packet (Blocks.order 7) (selected q check38)))).append
          ((skip_packet (Blocks.order 7) (selected q check39)).append
            ((skip_packet (Blocks.order 7) (selected q check40)).append
              (skip_packet (Blocks.order 7) (selected q check41)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-1929147915485639097697242059985591200279871552643576699694098902414884415987428237657197385474212)
      (-1845304156874673845808158719044322613495796847466228330020766415472303298332935048807386315378717) 2030 := by
  have q := later_sound
  exact (((((project (u:=958) (Blocks.order 8) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            ((skip_packet (Blocks.order 8) (selected q check3)).append
              (skip_packet (Blocks.order 8) (selected q check4))))).append
        (((skip_packet (Blocks.order 8) (selected q check5)).append
            (project (u:=300) (Blocks.order 8) q check6 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check7)).append
            ((skip_packet (Blocks.order 8) (selected q check8)).append
              (skip_packet (Blocks.order 8) (selected q check9)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check10)).append
            (project (u:=479) (Blocks.order 8) q check11 (by decide +kernel))).append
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
          ((project (u:=293) (Blocks.order 8) q check23 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check24)).append
              (skip_packet (Blocks.order 8) (selected q check25))))).append
        (((skip_packet (Blocks.order 8) (selected q check26)).append
            (skip_packet (Blocks.order 8) (selected q check27))).append
          ((skip_packet (Blocks.order 8) (selected q check28)).append
            ((skip_packet (Blocks.order 8) (selected q check29)).append
              (skip_packet (Blocks.order 8) (selected q check30)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check31)).append
            (skip_packet (Blocks.order 8) (selected q check32))).append
          ((skip_packet (Blocks.order 8) (selected q check33)).append
            ((skip_packet (Blocks.order 8) (selected q check34)).append
              (skip_packet (Blocks.order 8) (selected q check35))))).append
        (((skip_packet (Blocks.order 8) (selected q check36)).append
            ((skip_packet (Blocks.order 8) (selected q check37)).append
              (skip_packet (Blocks.order 8) (selected q check38)))).append
          ((skip_packet (Blocks.order 8) (selected q check39)).append
            ((skip_packet (Blocks.order 8) (selected q check40)).append
              (skip_packet (Blocks.order 8) (selected q check41)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater19

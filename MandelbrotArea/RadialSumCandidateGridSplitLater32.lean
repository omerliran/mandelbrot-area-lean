module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightLater32

/-!
# Individual orders in the later range, group 32
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater32
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343)
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389) 909514 := by
  have q := later_sound
  exact (((((project (u:=346779) (Blocks.order 3) q check0 (by decide +kernel)).append
            (project (u:=8343) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((project (u:=11426) (Blocks.order 3) q check2 (by decide +kernel)).append
            (project (u:=6968) (Blocks.order 3) q check3 (by decide +kernel)))).append
        (((project (u:=466) (Blocks.order 3) q check4 (by decide +kernel)).append
            (project (u:=1669) (Blocks.order 3) q check5 (by decide +kernel))).append
          ((project (u:=7233) (Blocks.order 3) q check6 (by decide +kernel)).append
            ((project (u:=12987) (Blocks.order 3) q check7 (by decide +kernel)).append
              (project (u:=3932) (Blocks.order 3) q check8 (by decide +kernel)))))).append
      ((((project (u:=152219) (Blocks.order 3) q check9 (by decide +kernel)).append
            (project (u:=2600) (Blocks.order 3) q check10 (by decide +kernel))).append
          ((project (u:=2725) (Blocks.order 3) q check11 (by decide +kernel)).append
            (project (u:=5419) (Blocks.order 3) q check12 (by decide +kernel)))).append
        (((project (u:=12505) (Blocks.order 3) q check13 (by decide +kernel)).append
            (project (u:=1283) (Blocks.order 3) q check14 (by decide +kernel))).append
          ((project (u:=2935) (Blocks.order 3) q check15 (by decide +kernel)).append
            ((project (u:=4046) (Blocks.order 3) q check16 (by decide +kernel)).append
              (project (u:=59171) (Blocks.order 3) q check17 (by decide +kernel))))))).append
    (((((project (u:=39300) (Blocks.order 3) q check18 (by decide +kernel)).append
            (project (u:=2502) (Blocks.order 3) q check19 (by decide +kernel))).append
          ((project (u:=3745) (Blocks.order 3) q check20 (by decide +kernel)).append
            (project (u:=42670) (Blocks.order 3) q check21 (by decide +kernel)))).append
        (((project (u:=4765) (Blocks.order 3) q check22 (by decide +kernel)).append
            (project (u:=3262) (Blocks.order 3) q check23 (by decide +kernel))).append
          ((project (u:=4105) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((project (u:=42182) (Blocks.order 3) q check25 (by decide +kernel)).append
              (project (u:=20456) (Blocks.order 3) q check26 (by decide +kernel)))))).append
      ((((project (u:=10673) (Blocks.order 3) q check27 (by decide +kernel)).append
            (project (u:=2792) (Blocks.order 3) q check28 (by decide +kernel))).append
          ((project (u:=20915) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=15474) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=9835) (Blocks.order 3) q check31 (by decide +kernel))))).append
        (((project (u:=8097) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=9272) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=13037) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=9209) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=4517) (Blocks.order 3) q check36 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343)
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389) 351676 := by
  have q := later_sound
  exact (((((project (u:=1062) (Blocks.order 4) q check0 (by decide +kernel)).append
            (project (u:=19820) (Blocks.order 4) q check1 (by decide +kernel))).append
          ((project (u:=1165) (Blocks.order 4) q check2 (by decide +kernel)).append
            (project (u:=3860) (Blocks.order 4) q check3 (by decide +kernel)))).append
        (((project (u:=199769) (Blocks.order 4) q check4 (by decide +kernel)).append
            (project (u:=1781) (Blocks.order 4) q check5 (by decide +kernel))).append
          ((project (u:=1314) (Blocks.order 4) q check6 (by decide +kernel)).append
            ((project (u:=993) (Blocks.order 4) q check7 (by decide +kernel)).append
              (project (u:=10125) (Blocks.order 4) q check8 (by decide +kernel)))))).append
      ((((project (u:=5889) (Blocks.order 4) q check9 (by decide +kernel)).append
            (project (u:=773) (Blocks.order 4) q check10 (by decide +kernel))).append
          ((project (u:=8962) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project (u:=730) (Blocks.order 4) q check12 (by decide +kernel)))).append
        (((project (u:=1462) (Blocks.order 4) q check13 (by decide +kernel)).append
            (project (u:=103) (Blocks.order 4) q check14 (by decide +kernel))).append
          ((project (u:=325) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((project (u:=2875) (Blocks.order 4) q check16 (by decide +kernel)).append
              (project (u:=6287) (Blocks.order 4) q check17 (by decide +kernel))))))).append
    (((((project (u:=2106) (Blocks.order 4) q check18 (by decide +kernel)).append
            (project (u:=6052) (Blocks.order 4) q check19 (by decide +kernel))).append
          ((project (u:=3847) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project (u:=4900) (Blocks.order 4) q check21 (by decide +kernel)))).append
        (((project (u:=1504) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project (u:=29240) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=1272) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project (u:=3486) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=3536) (Blocks.order 4) q check26 (by decide +kernel)))))).append
      ((((project (u:=3248) (Blocks.order 4) q check27 (by decide +kernel)).append
            (project (u:=2353) (Blocks.order 4) q check28 (by decide +kernel))).append
          ((project (u:=2642) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=1810) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=1596) (Blocks.order 4) q check31 (by decide +kernel))))).append
        (((project (u:=8752) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=1185) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=2074) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=3631) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=1147) (Blocks.order 4) q check36 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343)
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389) 55624 := by
  have q := later_sound
  exact (((((project (u:=2764) (Blocks.order 5) q check0 (by decide +kernel)).append
            (project (u:=1665) (Blocks.order 5) q check1 (by decide +kernel))).append
          ((project (u:=1007) (Blocks.order 5) q check2 (by decide +kernel)).append
            (project (u:=271) (Blocks.order 5) q check3 (by decide +kernel)))).append
        (((project (u:=15760) (Blocks.order 5) q check4 (by decide +kernel)).append
            (project (u:=869) (Blocks.order 5) q check5 (by decide +kernel))).append
          ((project (u:=75) (Blocks.order 5) q check6 (by decide +kernel)).append
            ((project (u:=1702) (Blocks.order 5) q check7 (by decide +kernel)).append
              (project (u:=1438) (Blocks.order 5) q check8 (by decide +kernel)))))).append
      ((((project (u:=874) (Blocks.order 5) q check9 (by decide +kernel)).append
            (project (u:=1001) (Blocks.order 5) q check10 (by decide +kernel))).append
          ((project (u:=1065) (Blocks.order 5) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 5) (selected q check12)))).append
        (((skip_packet (Blocks.order 5) (selected q check13)).append
            (project (u:=13) (Blocks.order 5) q check14 (by decide +kernel))).append
          ((skip_packet (Blocks.order 5) (selected q check15)).append
            ((project (u:=833) (Blocks.order 5) q check16 (by decide +kernel)).append
              (project (u:=655) (Blocks.order 5) q check17 (by decide +kernel))))))).append
    (((((project (u:=956) (Blocks.order 5) q check18 (by decide +kernel)).append
            (project (u:=907) (Blocks.order 5) q check19 (by decide +kernel))).append
          ((project (u:=820) (Blocks.order 5) q check20 (by decide +kernel)).append
            (project (u:=4886) (Blocks.order 5) q check21 (by decide +kernel)))).append
        (((project (u:=791) (Blocks.order 5) q check22 (by decide +kernel)).append
            (project (u:=3008) (Blocks.order 5) q check23 (by decide +kernel))).append
          ((project (u:=218) (Blocks.order 5) q check24 (by decide +kernel)).append
            ((project (u:=287) (Blocks.order 5) q check25 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check26)))))).append
      ((((skip_packet (Blocks.order 5) (selected q check27)).append
            (skip_packet (Blocks.order 5) (selected q check28))).append
          ((project (u:=12660) (Blocks.order 5) q check29 (by decide +kernel)).append
            ((skip_packet (Blocks.order 5) (selected q check30)).append
              (skip_packet (Blocks.order 5) (selected q check31))))).append
        (((project (u:=529) (Blocks.order 5) q check32 (by decide +kernel)).append
            (project (u:=225) (Blocks.order 5) q check33 (by decide +kernel))).append
          ((project (u:=58) (Blocks.order 5) q check34 (by decide +kernel)).append
            ((project (u:=287) (Blocks.order 5) q check35 (by decide +kernel)).append
              (skip_packet (Blocks.order 5) (selected q check36)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343)
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389) 77638 := by
  have q := later_sound
  exact (((((project (u:=270) (Blocks.order 6) q check0 (by decide +kernel)).append
            (project (u:=337) (Blocks.order 6) q check1 (by decide +kernel))).append
          ((project (u:=77) (Blocks.order 6) q check2 (by decide +kernel)).append
            (project (u:=928) (Blocks.order 6) q check3 (by decide +kernel)))).append
        (((project (u:=1476) (Blocks.order 6) q check4 (by decide +kernel)).append
            (project (u:=28) (Blocks.order 6) q check5 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check6)).append
            ((project (u:=187) (Blocks.order 6) q check7 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check8)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check9)).append
            (skip_packet (Blocks.order 6) (selected q check10))).append
          ((project (u:=639) (Blocks.order 6) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check12)))).append
        (((project (u:=60) (Blocks.order 6) q check13 (by decide +kernel)).append
            (project (u:=70607) (Blocks.order 6) q check14 (by decide +kernel))).append
          ((project (u:=968) (Blocks.order 6) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 6) (selected q check16)).append
              (skip_packet (Blocks.order 6) (selected q check17))))))).append
    (((((project (u:=16) (Blocks.order 6) q check18 (by decide +kernel)).append
            (skip_packet (Blocks.order 6) (selected q check19))).append
          ((skip_packet (Blocks.order 6) (selected q check20)).append
            (project (u:=223) (Blocks.order 6) q check21 (by decide +kernel)))).append
        (((project (u:=309) (Blocks.order 6) q check22 (by decide +kernel)).append
            (project (u:=392) (Blocks.order 6) q check23 (by decide +kernel))).append
          ((skip_packet (Blocks.order 6) (selected q check24)).append
            ((skip_packet (Blocks.order 6) (selected q check25)).append
              (skip_packet (Blocks.order 6) (selected q check26)))))).append
      ((((skip_packet (Blocks.order 6) (selected q check27)).append
            (skip_packet (Blocks.order 6) (selected q check28))).append
          ((project (u:=1031) (Blocks.order 6) q check29 (by decide +kernel)).append
            ((project (u:=90) (Blocks.order 6) q check30 (by decide +kernel)).append
              (skip_packet (Blocks.order 6) (selected q check31))))).append
        (((skip_packet (Blocks.order 6) (selected q check32)).append
            (skip_packet (Blocks.order 6) (selected q check33))).append
          ((skip_packet (Blocks.order 6) (selected q check34)).append
            ((skip_packet (Blocks.order 6) (selected q check35)).append
              (skip_packet (Blocks.order 6) (selected q check36)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343)
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389) 11777 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 7) (selected q check0)).append
            (skip_packet (Blocks.order 7) (selected q check1))).append
          ((skip_packet (Blocks.order 7) (selected q check2)).append
            (skip_packet (Blocks.order 7) (selected q check3)))).append
        (((project (u:=70) (Blocks.order 7) q check4 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check5))).append
          ((skip_packet (Blocks.order 7) (selected q check6)).append
            ((skip_packet (Blocks.order 7) (selected q check7)).append
              (skip_packet (Blocks.order 7) (selected q check8)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check9)).append
            (skip_packet (Blocks.order 7) (selected q check10))).append
          ((project (u:=184) (Blocks.order 7) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 7) (selected q check12)))).append
        (((skip_packet (Blocks.order 7) (selected q check13)).append
            (project (u:=7032) (Blocks.order 7) q check14 (by decide +kernel))).append
          ((project (u:=254) (Blocks.order 7) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check16)).append
              (skip_packet (Blocks.order 7) (selected q check17))))))).append
    (((((skip_packet (Blocks.order 7) (selected q check18)).append
            (skip_packet (Blocks.order 7) (selected q check19))).append
          ((skip_packet (Blocks.order 7) (selected q check20)).append
            (skip_packet (Blocks.order 7) (selected q check21)))).append
        (((skip_packet (Blocks.order 7) (selected q check22)).append
            (skip_packet (Blocks.order 7) (selected q check23))).append
          ((skip_packet (Blocks.order 7) (selected q check24)).append
            ((skip_packet (Blocks.order 7) (selected q check25)).append
              (skip_packet (Blocks.order 7) (selected q check26)))))).append
      ((((skip_packet (Blocks.order 7) (selected q check27)).append
            (skip_packet (Blocks.order 7) (selected q check28))).append
          ((skip_packet (Blocks.order 7) (selected q check29)).append
            ((skip_packet (Blocks.order 7) (selected q check30)).append
              (skip_packet (Blocks.order 7) (selected q check31))))).append
        (((skip_packet (Blocks.order 7) (selected q check32)).append
            (skip_packet (Blocks.order 7) (selected q check33))).append
          ((project (u:=4237) (Blocks.order 7) q check34 (by decide +kernel)).append
            ((skip_packet (Blocks.order 7) (selected q check35)).append
              (skip_packet (Blocks.order 7) (selected q check36)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-995324398380422695602308880943589372956842779809064894922609181399240731460916066594064840657343)
      (-826325043139792710828098646797295692006185071394135241470759686155584702076438349009682303912389) 1916 := by
  have q := later_sound
  exact (((((skip_packet (Blocks.order 8) (selected q check0)).append
            (skip_packet (Blocks.order 8) (selected q check1))).append
          ((skip_packet (Blocks.order 8) (selected q check2)).append
            (skip_packet (Blocks.order 8) (selected q check3)))).append
        (((skip_packet (Blocks.order 8) (selected q check4)).append
            (skip_packet (Blocks.order 8) (selected q check5))).append
          ((project (u:=272) (Blocks.order 8) q check6 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check7)).append
              (skip_packet (Blocks.order 8) (selected q check8)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check9)).append
            (skip_packet (Blocks.order 8) (selected q check10))).append
          ((skip_packet (Blocks.order 8) (selected q check11)).append
            (skip_packet (Blocks.order 8) (selected q check12)))).append
        (((skip_packet (Blocks.order 8) (selected q check13)).append
            (project (u:=942) (Blocks.order 8) q check14 (by decide +kernel))).append
          ((skip_packet (Blocks.order 8) (selected q check15)).append
            ((skip_packet (Blocks.order 8) (selected q check16)).append
              (skip_packet (Blocks.order 8) (selected q check17))))))).append
    (((((skip_packet (Blocks.order 8) (selected q check18)).append
            (skip_packet (Blocks.order 8) (selected q check19))).append
          ((skip_packet (Blocks.order 8) (selected q check20)).append
            (skip_packet (Blocks.order 8) (selected q check21)))).append
        (((skip_packet (Blocks.order 8) (selected q check22)).append
            (skip_packet (Blocks.order 8) (selected q check23))).append
          ((project (u:=265) (Blocks.order 8) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check25)).append
              (skip_packet (Blocks.order 8) (selected q check26)))))).append
      ((((skip_packet (Blocks.order 8) (selected q check27)).append
            (skip_packet (Blocks.order 8) (selected q check28))).append
          ((skip_packet (Blocks.order 8) (selected q check29)).append
            ((skip_packet (Blocks.order 8) (selected q check30)).append
              (skip_packet (Blocks.order 8) (selected q check31))))).append
        (((skip_packet (Blocks.order 8) (selected q check32)).append
            (skip_packet (Blocks.order 8) (selected q check33))).append
          ((project (u:=437) (Blocks.order 8) q check34 (by decide +kernel)).append
            ((skip_packet (Blocks.order 8) (selected q check35)).append
              (skip_packet (Blocks.order 8) (selected q check36)))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater32

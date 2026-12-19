module

public import MandelbrotArea.RadialSumCandidateGridProjection
import all MandelbrotArea.RadialSumCandidateGridBandEightEarly1

/-!
# Individual orders in the early range, group 1
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightEarly1
noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ p < 18) 40
      (-38981256045599996321413529551500753243504907430380030107471625828851794763065704409862460263528041036901219664925634672733836679460812376186311949185250613678125110799825892119483158621960214593411198373916873515494742391701579499782985454461875862451310955212417110188327314359967656443904)
      4550664089544219751858490418718862893629204078372929413398198483643560790193563022334457871069585171854600261895940735649514726595113685773144092804679140894983724817429043343818242010484957729820509715095173942576550325781290918638231974196946422777710988931358446559374937342953942483644 711061912 := by
  have q := early_sound
  exact (((((skip_packet (Blocks.order 3) check0).append
            (project_one (v:=points1) (Blocks.order 3) q check1 (by decide +kernel))).append
          ((skip_packet (Blocks.order 3) (selected q check2)).append
            (project_one (v:=points3) (Blocks.order 3) q check3 (by decide +kernel)))).append
        (((project_one (v:=points4) (Blocks.order 3) q check4 (by decide +kernel)).append
            (skip_packet (Blocks.order 3) check5)).append
          ((project_one (v:=points6) (Blocks.order 3) q check6 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) check7).append
              (project_one (v:=points8) (Blocks.order 3) q check8 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 3) check9).append
            (project_one (v:=points10) (Blocks.order 3) q check10 (by decide +kernel))).append
          ((project (u:=492) (Blocks.order 3) q check11 (by decide +kernel)).append
            (skip_packet (Blocks.order 3) check12))).append
        (((project_one (v:=points13) (Blocks.order 3) q check13 (by decide +kernel)).append
            (project (u:=10197) (Blocks.order 3) q check14 (by decide +kernel))).append
          ((skip_packet (Blocks.order 3) check15).append
            ((project_one (v:=points16) (Blocks.order 3) q check16 (by decide +kernel)).append
              (skip_packet (Blocks.order 3) check17)))))).append
    (((((skip_packet (Blocks.order 3) check18).append
            (skip_packet (Blocks.order 3) check19)).append
          ((skip_packet (Blocks.order 3) (selected q check20)).append
            (skip_packet (Blocks.order 3) check21))).append
        (((skip_packet (Blocks.order 3) (selected q check22)).append
            (skip_packet (Blocks.order 3) check23)).append
          ((project (u:=129) (Blocks.order 3) q check24 (by decide +kernel)).append
            ((skip_packet (Blocks.order 3) check25).append
              (skip_packet (Blocks.order 3) (selected q check26)))))).append
      ((((project_one (v:=points27) (Blocks.order 3) q check27 (by decide +kernel)).append
            (project (u:=232938913) (Blocks.order 3) q check28 (by decide +kernel))).append
          ((project (u:=265644) (Blocks.order 3) q check29 (by decide +kernel)).append
            ((project (u:=1556080) (Blocks.order 3) q check30 (by decide +kernel)).append
              (project (u:=235186685) (Blocks.order 3) q check31 (by decide +kernel))))).append
        (((project (u:=4314104) (Blocks.order 3) q check32 (by decide +kernel)).append
            (project (u:=493100) (Blocks.order 3) q check33 (by decide +kernel))).append
          ((project (u:=151209241) (Blocks.order 3) q check34 (by decide +kernel)).append
            ((project (u:=733310) (Blocks.order 3) q check35 (by decide +kernel)).append
              (project (u:=183873) (Blocks.order 3) q check36 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ p < 18) 40
      (-38981256045599996321413529551500753243504907430380030107471625828851794763065704409862460263528041036901219664925634672733836679460812376186311949185250613678125110799825892119483158621960214593411198373916873515494742391701579499782985454461875862451310955212417110188327314359967656443904)
      4550664089544219751858490418718862893629204078372929413398198483643560790193563022334457871069585171854600261895940735649514726595113685773144092804679140894983724817429043343818242010484957729820509715095173942576550325781290918638231974196946422777710988931358446559374937342953942483644 142052734 := by
  have q := early_sound
  exact (((((project_one (v:=points0) (Blocks.order 4) q check0 (by decide +kernel)).append
            (skip_packet (Blocks.order 4) check1)).append
          ((project (u:=1899) (Blocks.order 4) q check2 (by decide +kernel)).append
            (skip_packet (Blocks.order 4) check3))).append
        (((skip_packet (Blocks.order 4) check4).append
            (project_one (v:=points5) (Blocks.order 4) q check5 (by decide +kernel))).append
          ((skip_packet (Blocks.order 4) check6).append
            ((project_one (v:=points7) (Blocks.order 4) q check7 (by decide +kernel)).append
              (skip_packet (Blocks.order 4) check8))))).append
      ((((project_one (v:=points9) (Blocks.order 4) q check9 (by decide +kernel)).append
            (skip_packet (Blocks.order 4) check10)).append
          ((project (u:=123) (Blocks.order 4) q check11 (by decide +kernel)).append
            (project_one (v:=points12) (Blocks.order 4) q check12 (by decide +kernel)))).append
        (((skip_packet (Blocks.order 4) check13).append
            (project (u:=1700) (Blocks.order 4) q check14 (by decide +kernel))).append
          ((project_one (v:=points15) (Blocks.order 4) q check15 (by decide +kernel)).append
            ((skip_packet (Blocks.order 4) check16).append
              (project_one (v:=points17) (Blocks.order 4) q check17 (by decide +kernel))))))).append
    (((((project_one (v:=points18) (Blocks.order 4) q check18 (by decide +kernel)).append
            (project_one (v:=points19) (Blocks.order 4) q check19 (by decide +kernel))).append
          ((project (u:=58) (Blocks.order 4) q check20 (by decide +kernel)).append
            (project_one (v:=points21) (Blocks.order 4) q check21 (by decide +kernel)))).append
        (((project (u:=547) (Blocks.order 4) q check22 (by decide +kernel)).append
            (project_one (v:=points23) (Blocks.order 4) q check23 (by decide +kernel))).append
          ((project (u:=57) (Blocks.order 4) q check24 (by decide +kernel)).append
            ((project_one (v:=points25) (Blocks.order 4) q check25 (by decide +kernel)).append
              (project (u:=18) (Blocks.order 4) q check26 (by decide +kernel)))))).append
      ((((skip_packet (Blocks.order 4) check27).append
            (project (u:=30759813) (Blocks.order 4) q check28 (by decide +kernel))).append
          ((project (u:=46262765) (Blocks.order 4) q check29 (by decide +kernel)).append
            ((project (u:=18041410) (Blocks.order 4) q check30 (by decide +kernel)).append
              (project (u:=58527) (Blocks.order 4) q check31 (by decide +kernel))))).append
        (((project (u:=13005290) (Blocks.order 4) q check32 (by decide +kernel)).append
            (project (u:=8841858) (Blocks.order 4) q check33 (by decide +kernel))).append
          ((project (u:=15212124) (Blocks.order 4) q check34 (by decide +kernel)).append
            ((project (u:=5910412) (Blocks.order 4) q check35 (by decide +kernel)).append
              (project (u:=50003) (Blocks.order 4) q check36 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ p < 18) 40
      (-38981256045599996321413529551500753243504907430380030107471625828851794763065704409862460263528041036901219664925634672733836679460812376186311949185250613678125110799825892119483158621960214593411198373916873515494742391701579499782985454461875862451310955212417110188327314359967656443904)
      4550664089544219751858490418718862893629204078372929413398198483643560790193563022334457871069585171854600261895940735649514726595113685773144092804679140894983724817429043343818242010484957729820509715095173942576550325781290918638231974196946422777710988931358446559374937342953942483644 0 := by
  exact skip_packet (Blocks.order 5) proof

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ p < 18) 40
      (-38981256045599996321413529551500753243504907430380030107471625828851794763065704409862460263528041036901219664925634672733836679460812376186311949185250613678125110799825892119483158621960214593411198373916873515494742391701579499782985454461875862451310955212417110188327314359967656443904)
      4550664089544219751858490418718862893629204078372929413398198483643560790193563022334457871069585171854600261895940735649514726595113685773144092804679140894983724817429043343818242010484957729820509715095173942576550325781290918638231974196946422777710988931358446559374937342953942483644 0 := by
  exact skip_packet (Blocks.order 6) proof

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ p < 18) 40
      (-38981256045599996321413529551500753243504907430380030107471625828851794763065704409862460263528041036901219664925634672733836679460812376186311949185250613678125110799825892119483158621960214593411198373916873515494742391701579499782985454461875862451310955212417110188327314359967656443904)
      4550664089544219751858490418718862893629204078372929413398198483643560790193563022334457871069585171854600261895940735649514726595113685773144092804679140894983724817429043343818242010484957729820509715095173942576550325781290918638231974196946422777710988931358446559374937342953942483644 0 := by
  exact skip_packet (Blocks.order 7) proof

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ p < 18) 40
      (-38981256045599996321413529551500753243504907430380030107471625828851794763065704409862460263528041036901219664925634672733836679460812376186311949185250613678125110799825892119483158621960214593411198373916873515494742391701579499782985454461875862451310955212417110188327314359967656443904)
      4550664089544219751858490418718862893629204078372929413398198483643560790193563022334457871069585171854600261895940735649514726595113685773144092804679140894983724817429043343818242010484957729820509715095173942576550325781290918638231974196946422777710988931358446559374937342953942483644 0 := by
  exact skip_packet (Blocks.order 8) proof


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightEarly1

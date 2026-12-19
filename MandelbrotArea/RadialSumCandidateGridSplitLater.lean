module

public import MandelbrotArea.RadialSumCandidateGridSplitLater1
public import MandelbrotArea.RadialSumCandidateGridSplitLater2
public import MandelbrotArea.RadialSumCandidateGridSplitLater3
public import MandelbrotArea.RadialSumCandidateGridSplitLater4
public import MandelbrotArea.RadialSumCandidateGridSplitLater5
public import MandelbrotArea.RadialSumCandidateGridSplitLater6
public import MandelbrotArea.RadialSumCandidateGridSplitLater7
public import MandelbrotArea.RadialSumCandidateGridSplitLater8
public import MandelbrotArea.RadialSumCandidateGridSplitLater9
public import MandelbrotArea.RadialSumCandidateGridSplitLater10
public import MandelbrotArea.RadialSumCandidateGridSplitLater11
public import MandelbrotArea.RadialSumCandidateGridSplitLater12
public import MandelbrotArea.RadialSumCandidateGridSplitLater13
public import MandelbrotArea.RadialSumCandidateGridSplitLater14
public import MandelbrotArea.RadialSumCandidateGridSplitLater15
public import MandelbrotArea.RadialSumCandidateGridSplitLater16
public import MandelbrotArea.RadialSumCandidateGridSplitLater17
public import MandelbrotArea.RadialSumCandidateGridSplitLater18
public import MandelbrotArea.RadialSumCandidateGridSplitLater19
public import MandelbrotArea.RadialSumCandidateGridSplitLater20
public import MandelbrotArea.RadialSumCandidateGridSplitLater21
public import MandelbrotArea.RadialSumCandidateGridSplitLater22
public import MandelbrotArea.RadialSumCandidateGridSplitLater23
public import MandelbrotArea.RadialSumCandidateGridSplitLater24
public import MandelbrotArea.RadialSumCandidateGridSplitLater25
public import MandelbrotArea.RadialSumCandidateGridSplitLater26
public import MandelbrotArea.RadialSumCandidateGridSplitLater27
public import MandelbrotArea.RadialSumCandidateGridSplitLater28
public import MandelbrotArea.RadialSumCandidateGridSplitLater29
public import MandelbrotArea.RadialSumCandidateGridSplitLater30
public import MandelbrotArea.RadialSumCandidateGridSplitLater31
public import MandelbrotArea.RadialSumCandidateGridSplitLater32
public import MandelbrotArea.RadialSumCandidateGridSplitLater33
public import MandelbrotArea.RadialSumCandidateGridSplitLater34
public import MandelbrotArea.RadialSumCandidateGridSplitLater35
public import MandelbrotArea.RadialSumCandidateGridSplitLater36
public import MandelbrotArea.RadialSumCandidateGridSplitLater37
public import MandelbrotArea.RadialSumCandidateGridSplitLater38
public import MandelbrotArea.RadialSumCandidateGridSplitLater39
public import MandelbrotArea.RadialSumCandidateGridSplitLater40
public import MandelbrotArea.RadialSumCandidateGridSplitLater41
public import MandelbrotArea.RadialSumCandidateGridSplitLater42
public import MandelbrotArea.RadialSumCandidateGridSplitLater43
public import MandelbrotArea.RadialSumCandidateGridSplitLater44
public import MandelbrotArea.RadialSumCandidateGridSplitLater45
public import MandelbrotArea.RadialSumCandidateGridSplitLater46
public import MandelbrotArea.RadialSumCandidateGridSplitLater47
public import MandelbrotArea.RadialSumCandidateGridSplitLater48
public import MandelbrotArea.RadialSumCandidateGridSplitLater49
public import MandelbrotArea.RadialSumCandidateGridSplitLater50
public import MandelbrotArea.RadialSumCandidateGridSplitLater51
public import MandelbrotArea.RadialSumCandidateGridSplitLater52
public import MandelbrotArea.RadialSumCandidateGridSplitLater53
public import MandelbrotArea.RadialSumCandidateGridSplitLater54
public import MandelbrotArea.RadialSumCandidateGridSplitLater55
public import MandelbrotArea.RadialSumCandidateGridSplitLater56
public import MandelbrotArea.RadialSumCandidateGridSplitLater57
public import MandelbrotArea.RadialSumCandidateGridSplitLater58
public import MandelbrotArea.RadialSumCandidateGridSplitLater59
public import MandelbrotArea.RadialSumCandidateGridSplitLater60
public import MandelbrotArea.RadialSumCandidateGridSplitLater61
public import MandelbrotArea.RadialSumCandidateGridSplitLater62

/-!
# Dyadic projections of the later range
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.SplitLater
noncomputable section

set_option maxHeartbeats 4000000 in
public theorem layer3 :
    Selected (Blocks.order 3) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 128111689 := by
  exact (((((EightLater1.layer3).append
            ((EightLater2.layer3).append
              (EightLater3.layer3))).append
          (((EightLater4.layer3).append
              (EightLater5.layer3)).append
            ((EightLater6.layer3).append
              (EightLater7.layer3)))).append
        ((((EightLater8.layer3).append
              (EightLater9.layer3)).append
            ((EightLater10.layer3).append
              (EightLater11.layer3))).append
          (((EightLater12.layer3).append
              (EightLater13.layer3)).append
            ((EightLater14.layer3).append
              (EightLater15.layer3))))).append
      (((((EightLater16.layer3).append
              (EightLater17.layer3)).append
            ((EightLater18.layer3).append
              (EightLater19.layer3))).append
          (((EightLater20.layer3).append
              (EightLater21.layer3)).append
            ((EightLater22.layer3).append
              (EightLater23.layer3)))).append
        ((((EightLater24.layer3).append
              (EightLater25.layer3)).append
            ((EightLater26.layer3).append
              (EightLater27.layer3))).append
          (((EightLater28.layer3).append
              (EightLater29.layer3)).append
            ((EightLater30.layer3).append
              (EightLater31.layer3)))))).append
    (((((EightLater32.layer3).append
            ((EightLater33.layer3).append
              (EightLater34.layer3))).append
          (((EightLater35.layer3).append
              (EightLater36.layer3)).append
            ((EightLater37.layer3).append
              (EightLater38.layer3)))).append
        ((((EightLater39.layer3).append
              (EightLater40.layer3)).append
            ((EightLater41.layer3).append
              (EightLater42.layer3))).append
          (((EightLater43.layer3).append
              (EightLater44.layer3)).append
            ((EightLater45.layer3).append
              (EightLater46.layer3))))).append
      (((((EightLater47.layer3).append
              (EightLater48.layer3)).append
            ((EightLater49.layer3).append
              (EightLater50.layer3))).append
          (((EightLater51.layer3).append
              (EightLater52.layer3)).append
            ((EightLater53.layer3).append
              (EightLater54.layer3)))).append
        ((((EightLater55.layer3).append
              (EightLater56.layer3)).append
            ((EightLater57.layer3).append
              (EightLater58.layer3))).append
          (((EightLater59.layer3).append
              (EightLater60.layer3)).append
            ((EightLater61.layer3).append
              (EightLater62.layer3))))))

set_option maxHeartbeats 4000000 in
public theorem layer4 :
    Selected (Blocks.order 4) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 28118393 := by
  exact (((((EightLater1.layer4).append
            ((EightLater2.layer4).append
              (EightLater3.layer4))).append
          (((EightLater4.layer4).append
              (EightLater5.layer4)).append
            ((EightLater6.layer4).append
              (EightLater7.layer4)))).append
        ((((EightLater8.layer4).append
              (EightLater9.layer4)).append
            ((EightLater10.layer4).append
              (EightLater11.layer4))).append
          (((EightLater12.layer4).append
              (EightLater13.layer4)).append
            ((EightLater14.layer4).append
              (EightLater15.layer4))))).append
      (((((EightLater16.layer4).append
              (EightLater17.layer4)).append
            ((EightLater18.layer4).append
              (EightLater19.layer4))).append
          (((EightLater20.layer4).append
              (EightLater21.layer4)).append
            ((EightLater22.layer4).append
              (EightLater23.layer4)))).append
        ((((EightLater24.layer4).append
              (EightLater25.layer4)).append
            ((EightLater26.layer4).append
              (EightLater27.layer4))).append
          (((EightLater28.layer4).append
              (EightLater29.layer4)).append
            ((EightLater30.layer4).append
              (EightLater31.layer4)))))).append
    (((((EightLater32.layer4).append
            ((EightLater33.layer4).append
              (EightLater34.layer4))).append
          (((EightLater35.layer4).append
              (EightLater36.layer4)).append
            ((EightLater37.layer4).append
              (EightLater38.layer4)))).append
        ((((EightLater39.layer4).append
              (EightLater40.layer4)).append
            ((EightLater41.layer4).append
              (EightLater42.layer4))).append
          (((EightLater43.layer4).append
              (EightLater44.layer4)).append
            ((EightLater45.layer4).append
              (EightLater46.layer4))))).append
      (((((EightLater47.layer4).append
              (EightLater48.layer4)).append
            ((EightLater49.layer4).append
              (EightLater50.layer4))).append
          (((EightLater51.layer4).append
              (EightLater52.layer4)).append
            ((EightLater53.layer4).append
              (EightLater54.layer4)))).append
        ((((EightLater55.layer4).append
              (EightLater56.layer4)).append
            ((EightLater57.layer4).append
              (EightLater58.layer4))).append
          (((EightLater59.layer4).append
              (EightLater60.layer4)).append
            ((EightLater61.layer4).append
              (EightLater62.layer4))))))

set_option maxHeartbeats 4000000 in
public theorem layer5 :
    Selected (Blocks.order 5) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 33454609 := by
  exact (((((EightLater1.layer5).append
            ((EightLater2.layer5).append
              (EightLater3.layer5))).append
          (((EightLater4.layer5).append
              (EightLater5.layer5)).append
            ((EightLater6.layer5).append
              (EightLater7.layer5)))).append
        ((((EightLater8.layer5).append
              (EightLater9.layer5)).append
            ((EightLater10.layer5).append
              (EightLater11.layer5))).append
          (((EightLater12.layer5).append
              (EightLater13.layer5)).append
            ((EightLater14.layer5).append
              (EightLater15.layer5))))).append
      (((((EightLater16.layer5).append
              (EightLater17.layer5)).append
            ((EightLater18.layer5).append
              (EightLater19.layer5))).append
          (((EightLater20.layer5).append
              (EightLater21.layer5)).append
            ((EightLater22.layer5).append
              (EightLater23.layer5)))).append
        ((((EightLater24.layer5).append
              (EightLater25.layer5)).append
            ((EightLater26.layer5).append
              (EightLater27.layer5))).append
          (((EightLater28.layer5).append
              (EightLater29.layer5)).append
            ((EightLater30.layer5).append
              (EightLater31.layer5)))))).append
    (((((EightLater32.layer5).append
            ((EightLater33.layer5).append
              (EightLater34.layer5))).append
          (((EightLater35.layer5).append
              (EightLater36.layer5)).append
            ((EightLater37.layer5).append
              (EightLater38.layer5)))).append
        ((((EightLater39.layer5).append
              (EightLater40.layer5)).append
            ((EightLater41.layer5).append
              (EightLater42.layer5))).append
          (((EightLater43.layer5).append
              (EightLater44.layer5)).append
            ((EightLater45.layer5).append
              (EightLater46.layer5))))).append
      (((((EightLater47.layer5).append
              (EightLater48.layer5)).append
            ((EightLater49.layer5).append
              (EightLater50.layer5))).append
          (((EightLater51.layer5).append
              (EightLater52.layer5)).append
            ((EightLater53.layer5).append
              (EightLater54.layer5)))).append
        ((((EightLater55.layer5).append
              (EightLater56.layer5)).append
            ((EightLater57.layer5).append
              (EightLater58.layer5))).append
          (((EightLater59.layer5).append
              (EightLater60.layer5)).append
            ((EightLater61.layer5).append
              (EightLater62.layer5))))))

set_option maxHeartbeats 4000000 in
public theorem layer6 :
    Selected (Blocks.order 6) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 6364901 := by
  exact (((((EightLater1.layer6).append
            ((EightLater2.layer6).append
              (EightLater3.layer6))).append
          (((EightLater4.layer6).append
              (EightLater5.layer6)).append
            ((EightLater6.layer6).append
              (EightLater7.layer6)))).append
        ((((EightLater8.layer6).append
              (EightLater9.layer6)).append
            ((EightLater10.layer6).append
              (EightLater11.layer6))).append
          (((EightLater12.layer6).append
              (EightLater13.layer6)).append
            ((EightLater14.layer6).append
              (EightLater15.layer6))))).append
      (((((EightLater16.layer6).append
              (EightLater17.layer6)).append
            ((EightLater18.layer6).append
              (EightLater19.layer6))).append
          (((EightLater20.layer6).append
              (EightLater21.layer6)).append
            ((EightLater22.layer6).append
              (EightLater23.layer6)))).append
        ((((EightLater24.layer6).append
              (EightLater25.layer6)).append
            ((EightLater26.layer6).append
              (EightLater27.layer6))).append
          (((EightLater28.layer6).append
              (EightLater29.layer6)).append
            ((EightLater30.layer6).append
              (EightLater31.layer6)))))).append
    (((((EightLater32.layer6).append
            ((EightLater33.layer6).append
              (EightLater34.layer6))).append
          (((EightLater35.layer6).append
              (EightLater36.layer6)).append
            ((EightLater37.layer6).append
              (EightLater38.layer6)))).append
        ((((EightLater39.layer6).append
              (EightLater40.layer6)).append
            ((EightLater41.layer6).append
              (EightLater42.layer6))).append
          (((EightLater43.layer6).append
              (EightLater44.layer6)).append
            ((EightLater45.layer6).append
              (EightLater46.layer6))))).append
      (((((EightLater47.layer6).append
              (EightLater48.layer6)).append
            ((EightLater49.layer6).append
              (EightLater50.layer6))).append
          (((EightLater51.layer6).append
              (EightLater52.layer6)).append
            ((EightLater53.layer6).append
              (EightLater54.layer6)))).append
        ((((EightLater55.layer6).append
              (EightLater56.layer6)).append
            ((EightLater57.layer6).append
              (EightLater58.layer6))).append
          (((EightLater59.layer6).append
              (EightLater60.layer6)).append
            ((EightLater61.layer6).append
              (EightLater62.layer6))))))

set_option maxHeartbeats 4000000 in
public theorem layer7 :
    Selected (Blocks.order 7) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 1068506 := by
  exact (((((EightLater1.layer7).append
            ((EightLater2.layer7).append
              (EightLater3.layer7))).append
          (((EightLater4.layer7).append
              (EightLater5.layer7)).append
            ((EightLater6.layer7).append
              (EightLater7.layer7)))).append
        ((((EightLater8.layer7).append
              (EightLater9.layer7)).append
            ((EightLater10.layer7).append
              (EightLater11.layer7))).append
          (((EightLater12.layer7).append
              (EightLater13.layer7)).append
            ((EightLater14.layer7).append
              (EightLater15.layer7))))).append
      (((((EightLater16.layer7).append
              (EightLater17.layer7)).append
            ((EightLater18.layer7).append
              (EightLater19.layer7))).append
          (((EightLater20.layer7).append
              (EightLater21.layer7)).append
            ((EightLater22.layer7).append
              (EightLater23.layer7)))).append
        ((((EightLater24.layer7).append
              (EightLater25.layer7)).append
            ((EightLater26.layer7).append
              (EightLater27.layer7))).append
          (((EightLater28.layer7).append
              (EightLater29.layer7)).append
            ((EightLater30.layer7).append
              (EightLater31.layer7)))))).append
    (((((EightLater32.layer7).append
            ((EightLater33.layer7).append
              (EightLater34.layer7))).append
          (((EightLater35.layer7).append
              (EightLater36.layer7)).append
            ((EightLater37.layer7).append
              (EightLater38.layer7)))).append
        ((((EightLater39.layer7).append
              (EightLater40.layer7)).append
            ((EightLater41.layer7).append
              (EightLater42.layer7))).append
          (((EightLater43.layer7).append
              (EightLater44.layer7)).append
            ((EightLater45.layer7).append
              (EightLater46.layer7))))).append
      (((((EightLater47.layer7).append
              (EightLater48.layer7)).append
            ((EightLater49.layer7).append
              (EightLater50.layer7))).append
          (((EightLater51.layer7).append
              (EightLater52.layer7)).append
            ((EightLater53.layer7).append
              (EightLater54.layer7)))).append
        ((((EightLater55.layer7).append
              (EightLater56.layer7)).append
            ((EightLater57.layer7).append
              (EightLater58.layer7))).append
          (((EightLater59.layer7).append
              (EightLater60.layer7)).append
            ((EightLater61.layer7).append
              (EightLater62.layer7))))))

set_option maxHeartbeats 4000000 in
public theorem layer8 :
    Selected (Blocks.order 8) (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 190045 := by
  exact (((((EightLater1.layer8).append
            ((EightLater2.layer8).append
              (EightLater3.layer8))).append
          (((EightLater4.layer8).append
              (EightLater5.layer8)).append
            ((EightLater6.layer8).append
              (EightLater7.layer8)))).append
        ((((EightLater8.layer8).append
              (EightLater9.layer8)).append
            ((EightLater10.layer8).append
              (EightLater11.layer8))).append
          (((EightLater12.layer8).append
              (EightLater13.layer8)).append
            ((EightLater14.layer8).append
              (EightLater15.layer8))))).append
      (((((EightLater16.layer8).append
              (EightLater17.layer8)).append
            ((EightLater18.layer8).append
              (EightLater19.layer8))).append
          (((EightLater20.layer8).append
              (EightLater21.layer8)).append
            ((EightLater22.layer8).append
              (EightLater23.layer8)))).append
        ((((EightLater24.layer8).append
              (EightLater25.layer8)).append
            ((EightLater26.layer8).append
              (EightLater27.layer8))).append
          (((EightLater28.layer8).append
              (EightLater29.layer8)).append
            ((EightLater30.layer8).append
              (EightLater31.layer8)))))).append
    (((((EightLater32.layer8).append
            ((EightLater33.layer8).append
              (EightLater34.layer8))).append
          (((EightLater35.layer8).append
              (EightLater36.layer8)).append
            ((EightLater37.layer8).append
              (EightLater38.layer8)))).append
        ((((EightLater39.layer8).append
              (EightLater40.layer8)).append
            ((EightLater41.layer8).append
              (EightLater42.layer8))).append
          (((EightLater43.layer8).append
              (EightLater44.layer8)).append
            ((EightLater45.layer8).append
              (EightLater46.layer8))))).append
      (((((EightLater47.layer8).append
              (EightLater48.layer8)).append
            ((EightLater49.layer8).append
              (EightLater50.layer8))).append
          (((EightLater51.layer8).append
              (EightLater52.layer8)).append
            ((EightLater53.layer8).append
              (EightLater54.layer8)))).append
        ((((EightLater55.layer8).append
              (EightLater56.layer8)).append
            ((EightLater57.layer8).append
              (EightLater58.layer8))).append
          (((EightLater59.layer8).append
              (EightLater60.layer8)).append
            ((EightLater61.layer8).append
              (EightLater62.layer8))))))


end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.SplitLater

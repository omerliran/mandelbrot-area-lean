module

public import MandelbrotArea.RadialSumCandidateGridBandEightLater1
public import MandelbrotArea.RadialSumCandidateGridBandEightLater2
public import MandelbrotArea.RadialSumCandidateGridBandEightLater3
public import MandelbrotArea.RadialSumCandidateGridBandEightLater4
public import MandelbrotArea.RadialSumCandidateGridBandEightLater5
public import MandelbrotArea.RadialSumCandidateGridBandEightLater6
public import MandelbrotArea.RadialSumCandidateGridBandEightLater7
public import MandelbrotArea.RadialSumCandidateGridBandEightLater8
public import MandelbrotArea.RadialSumCandidateGridBandEightLater9
public import MandelbrotArea.RadialSumCandidateGridBandEightLater10
public import MandelbrotArea.RadialSumCandidateGridBandEightLater11
public import MandelbrotArea.RadialSumCandidateGridBandEightLater12
public import MandelbrotArea.RadialSumCandidateGridBandEightLater13
public import MandelbrotArea.RadialSumCandidateGridBandEightLater14
public import MandelbrotArea.RadialSumCandidateGridBandEightLater15
public import MandelbrotArea.RadialSumCandidateGridBandEightLater16
public import MandelbrotArea.RadialSumCandidateGridBandEightLater17
public import MandelbrotArea.RadialSumCandidateGridBandEightLater18
public import MandelbrotArea.RadialSumCandidateGridBandEightLater19
public import MandelbrotArea.RadialSumCandidateGridBandEightLater20
public import MandelbrotArea.RadialSumCandidateGridBandEightLater21
public import MandelbrotArea.RadialSumCandidateGridBandEightLater22
public import MandelbrotArea.RadialSumCandidateGridBandEightLater23
public import MandelbrotArea.RadialSumCandidateGridBandEightLater24
public import MandelbrotArea.RadialSumCandidateGridBandEightLater25
public import MandelbrotArea.RadialSumCandidateGridBandEightLater26
public import MandelbrotArea.RadialSumCandidateGridBandEightLater27
public import MandelbrotArea.RadialSumCandidateGridBandEightLater28
public import MandelbrotArea.RadialSumCandidateGridBandEightLater29
public import MandelbrotArea.RadialSumCandidateGridBandEightLater30
public import MandelbrotArea.RadialSumCandidateGridBandEightLater31
public import MandelbrotArea.RadialSumCandidateGridBandEightLater32
public import MandelbrotArea.RadialSumCandidateGridBandEightLater33
public import MandelbrotArea.RadialSumCandidateGridBandEightLater34
public import MandelbrotArea.RadialSumCandidateGridBandEightLater35
public import MandelbrotArea.RadialSumCandidateGridBandEightLater36
public import MandelbrotArea.RadialSumCandidateGridBandEightLater37
public import MandelbrotArea.RadialSumCandidateGridBandEightLater38
public import MandelbrotArea.RadialSumCandidateGridBandEightLater39
public import MandelbrotArea.RadialSumCandidateGridBandEightLater40
public import MandelbrotArea.RadialSumCandidateGridBandEightLater41
public import MandelbrotArea.RadialSumCandidateGridBandEightLater42
public import MandelbrotArea.RadialSumCandidateGridBandEightLater43
public import MandelbrotArea.RadialSumCandidateGridBandEightLater44
public import MandelbrotArea.RadialSumCandidateGridBandEightLater45
public import MandelbrotArea.RadialSumCandidateGridBandEightLater46
public import MandelbrotArea.RadialSumCandidateGridBandEightLater47
public import MandelbrotArea.RadialSumCandidateGridBandEightLater48
public import MandelbrotArea.RadialSumCandidateGridBandEightLater49
public import MandelbrotArea.RadialSumCandidateGridBandEightLater50
public import MandelbrotArea.RadialSumCandidateGridBandEightLater51
public import MandelbrotArea.RadialSumCandidateGridBandEightLater52
public import MandelbrotArea.RadialSumCandidateGridBandEightLater53
public import MandelbrotArea.RadialSumCandidateGridBandEightLater54
public import MandelbrotArea.RadialSumCandidateGridBandEightLater55
public import MandelbrotArea.RadialSumCandidateGridBandEightLater56
public import MandelbrotArea.RadialSumCandidateGridBandEightLater57
public import MandelbrotArea.RadialSumCandidateGridBandEightLater58
public import MandelbrotArea.RadialSumCandidateGridBandEightLater59
public import MandelbrotArea.RadialSumCandidateGridBandEightLater60
public import MandelbrotArea.RadialSumCandidateGridBandEightLater61
public import MandelbrotArea.RadialSumCandidateGridBandEightLater62

/-!
# Combined later area certificate for eight periods
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater
noncomputable section

set_option maxHeartbeats 4000000 in
public theorem proof :
    Selected eight (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      997539302505557246277793092568734667750235839385760327670567435526391472781688165639335981619025 197308143 := by
  exact (((((EightLater1.proof).append
            ((EightLater2.proof).append
              (EightLater3.proof))).append
          (((EightLater4.proof).append
              (EightLater5.proof)).append
            ((EightLater6.proof).append
              (EightLater7.proof)))).append
        ((((EightLater8.proof).append
              (EightLater9.proof)).append
            ((EightLater10.proof).append
              (EightLater11.proof))).append
          (((EightLater12.proof).append
              (EightLater13.proof)).append
            ((EightLater14.proof).append
              (EightLater15.proof))))).append
      (((((EightLater16.proof).append
              (EightLater17.proof)).append
            ((EightLater18.proof).append
              (EightLater19.proof))).append
          (((EightLater20.proof).append
              (EightLater21.proof)).append
            ((EightLater22.proof).append
              (EightLater23.proof)))).append
        ((((EightLater24.proof).append
              (EightLater25.proof)).append
            ((EightLater26.proof).append
              (EightLater27.proof))).append
          (((EightLater28.proof).append
              (EightLater29.proof)).append
            ((EightLater30.proof).append
              (EightLater31.proof)))))).append
    (((((EightLater32.proof).append
            ((EightLater33.proof).append
              (EightLater34.proof))).append
          (((EightLater35.proof).append
              (EightLater36.proof)).append
            ((EightLater37.proof).append
              (EightLater38.proof)))).append
        ((((EightLater39.proof).append
              (EightLater40.proof)).append
            ((EightLater41.proof).append
              (EightLater42.proof))).append
          (((EightLater43.proof).append
              (EightLater44.proof)).append
            ((EightLater45.proof).append
              (EightLater46.proof))))).append
      (((((EightLater47.proof).append
              (EightLater48.proof)).append
            ((EightLater49.proof).append
              (EightLater50.proof))).append
          (((EightLater51.proof).append
              (EightLater52.proof)).append
            ((EightLater53.proof).append
              (EightLater54.proof)))).append
        ((((EightLater55.proof).append
              (EightLater56.proof)).append
            ((EightLater57.proof).append
              (EightLater58.proof))).append
          (((EightLater59.proof).append
              (EightLater60.proof)).append
            ((EightLater61.proof).append
              (EightLater62.proof))))))

end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.EightLater

module

public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater1
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater2
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater3
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater4
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater5
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater6
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater7
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater8
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater9
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater10
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater11
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater12
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater13
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater14
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater15
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater16
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater17
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater18
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater19
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater20
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater21
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater22
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater23
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater24
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater25
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater26
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater27
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater28
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater29
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater30
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater31
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater32
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater33
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater34
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater35
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater36
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater37
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater38
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater39
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater40
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater41
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater42
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater43
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater44
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater45
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater46
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater47
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater48
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater49
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater50
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater51
public import MandelbrotArea.RadialSumCandidateGridBandTwiceLater52

/-!
# Combined later area certificate for twice periods
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.TwiceLater
noncomputable section

set_option maxHeartbeats 4000000 in
public theorem proof :
    Selected once (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      1001688263480367011984179842734847170677323488463612556760128842612646842728158161565577868257389 379061874 := by
  exact (((((TwiceLater1.proof).append
            ((TwiceLater2.proof).append
              (TwiceLater3.proof))).append
          ((TwiceLater4.proof).append
            ((TwiceLater5.proof).append
              (TwiceLater6.proof)))).append
        (((TwiceLater7.proof).append
            ((TwiceLater8.proof).append
              (TwiceLater9.proof))).append
          (((TwiceLater10.proof).append
              (TwiceLater11.proof)).append
            ((TwiceLater12.proof).append
              (TwiceLater13.proof))))).append
      ((((TwiceLater14.proof).append
            ((TwiceLater15.proof).append
              (TwiceLater16.proof))).append
          ((TwiceLater17.proof).append
            ((TwiceLater18.proof).append
              (TwiceLater19.proof)))).append
        (((TwiceLater20.proof).append
            ((TwiceLater21.proof).append
              (TwiceLater22.proof))).append
          (((TwiceLater23.proof).append
              (TwiceLater24.proof)).append
            ((TwiceLater25.proof).append
              (TwiceLater26.proof)))))).append
    (((((TwiceLater27.proof).append
            ((TwiceLater28.proof).append
              (TwiceLater29.proof))).append
          ((TwiceLater30.proof).append
            ((TwiceLater31.proof).append
              (TwiceLater32.proof)))).append
        (((TwiceLater33.proof).append
            ((TwiceLater34.proof).append
              (TwiceLater35.proof))).append
          (((TwiceLater36.proof).append
              (TwiceLater37.proof)).append
            ((TwiceLater38.proof).append
              (TwiceLater39.proof))))).append
      ((((TwiceLater40.proof).append
            ((TwiceLater41.proof).append
              (TwiceLater42.proof))).append
          ((TwiceLater43.proof).append
            ((TwiceLater44.proof).append
              (TwiceLater45.proof)))).append
        (((TwiceLater46.proof).append
            ((TwiceLater47.proof).append
              (TwiceLater48.proof))).append
          (((TwiceLater49.proof).append
              (TwiceLater50.proof)).append
            ((TwiceLater51.proof).append
              (TwiceLater52.proof))))))

end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.TwiceLater

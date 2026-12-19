module

public import MandelbrotArea.RadialSumCandidateGridBandFourthLater1
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater2
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater3
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater4
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater5
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater6
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater7
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater8
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater9
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater10
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater11
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater12
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater13
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater14
public import MandelbrotArea.RadialSumCandidateGridBandFourthLater15

/-!
# Combined later area certificate for fourth periods
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.FourthLater
noncomputable section

set_option maxHeartbeats 4000000 in
public theorem proof :
    Selected fourth (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      977680502918159246825467286270327622714287650358206887559586842961671926410670779073963413913526 224139570 := by
  exact (((FourthLater1.proof).append
        ((FourthLater2.proof).append
          (FourthLater3.proof))).append
      (((FourthLater4.proof).append
          (FourthLater5.proof)).append
        ((FourthLater6.proof).append
          (FourthLater7.proof)))).append
    ((((FourthLater8.proof).append
          (FourthLater9.proof)).append
        ((FourthLater10.proof).append
          (FourthLater11.proof))).append
      (((FourthLater12.proof).append
          (FourthLater13.proof)).append
        ((FourthLater14.proof).append
          (FourthLater15.proof))))

end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.FourthLater

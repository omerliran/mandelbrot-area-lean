module

public import MandelbrotArea.RadialSumCandidateGridBandOddLater1
public import MandelbrotArea.RadialSumCandidateGridBandOddLater2
public import MandelbrotArea.RadialSumCandidateGridBandOddLater3
public import MandelbrotArea.RadialSumCandidateGridBandOddLater4
public import MandelbrotArea.RadialSumCandidateGridBandOddLater5
public import MandelbrotArea.RadialSumCandidateGridBandOddLater6
public import MandelbrotArea.RadialSumCandidateGridBandOddLater7
public import MandelbrotArea.RadialSumCandidateGridBandOddLater8
public import MandelbrotArea.RadialSumCandidateGridBandOddLater9
public import MandelbrotArea.RadialSumCandidateGridBandOddLater10
public import MandelbrotArea.RadialSumCandidateGridBandOddLater11
public import MandelbrotArea.RadialSumCandidateGridBandOddLater12
public import MandelbrotArea.RadialSumCandidateGridBandOddLater13
public import MandelbrotArea.RadialSumCandidateGridBandOddLater14
public import MandelbrotArea.RadialSumCandidateGridBandOddLater15
public import MandelbrotArea.RadialSumCandidateGridBandOddLater16
public import MandelbrotArea.RadialSumCandidateGridBandOddLater17
public import MandelbrotArea.RadialSumCandidateGridBandOddLater18
public import MandelbrotArea.RadialSumCandidateGridBandOddLater19
public import MandelbrotArea.RadialSumCandidateGridBandOddLater20
public import MandelbrotArea.RadialSumCandidateGridBandOddLater21
public import MandelbrotArea.RadialSumCandidateGridBandOddLater22
public import MandelbrotArea.RadialSumCandidateGridBandOddLater23
public import MandelbrotArea.RadialSumCandidateGridBandOddLater24
public import MandelbrotArea.RadialSumCandidateGridBandOddLater25
public import MandelbrotArea.RadialSumCandidateGridBandOddLater26
public import MandelbrotArea.RadialSumCandidateGridBandOddLater27
public import MandelbrotArea.RadialSumCandidateGridBandOddLater28
public import MandelbrotArea.RadialSumCandidateGridBandOddLater29
public import MandelbrotArea.RadialSumCandidateGridBandOddLater30
public import MandelbrotArea.RadialSumCandidateGridBandOddLater31
public import MandelbrotArea.RadialSumCandidateGridBandOddLater32
public import MandelbrotArea.RadialSumCandidateGridBandOddLater33
public import MandelbrotArea.RadialSumCandidateGridBandOddLater34
public import MandelbrotArea.RadialSumCandidateGridBandOddLater35
public import MandelbrotArea.RadialSumCandidateGridBandOddLater36
public import MandelbrotArea.RadialSumCandidateGridBandOddLater37
public import MandelbrotArea.RadialSumCandidateGridBandOddLater38
public import MandelbrotArea.RadialSumCandidateGridBandOddLater39
public import MandelbrotArea.RadialSumCandidateGridBandOddLater40
public import MandelbrotArea.RadialSumCandidateGridBandOddLater41
public import MandelbrotArea.RadialSumCandidateGridBandOddLater42
public import MandelbrotArea.RadialSumCandidateGridBandOddLater43
public import MandelbrotArea.RadialSumCandidateGridBandOddLater44
public import MandelbrotArea.RadialSumCandidateGridBandOddLater45
public import MandelbrotArea.RadialSumCandidateGridBandOddLater46
public import MandelbrotArea.RadialSumCandidateGridBandOddLater47
public import MandelbrotArea.RadialSumCandidateGridBandOddLater48

/-!
# Combined later area certificate for odd periods
-/

namespace MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.OddLater
noncomputable section

set_option maxHeartbeats 4000000 in
public theorem proof :
    Selected oddFromFive (fun p ↦ 18 ≤ p) 8
      (-8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746304)
      986180160342040500994352010727757242838106382055515848201714328785853355353525403315949692660346 356446155 := by
  exact (((((OddLater1.proof).append
            ((OddLater2.proof).append
              (OddLater3.proof))).append
          ((OddLater4.proof).append
            ((OddLater5.proof).append
              (OddLater6.proof)))).append
        (((OddLater7.proof).append
            ((OddLater8.proof).append
              (OddLater9.proof))).append
          ((OddLater10.proof).append
            ((OddLater11.proof).append
              (OddLater12.proof))))).append
      ((((OddLater13.proof).append
            ((OddLater14.proof).append
              (OddLater15.proof))).append
          ((OddLater16.proof).append
            ((OddLater17.proof).append
              (OddLater18.proof)))).append
        (((OddLater19.proof).append
            ((OddLater20.proof).append
              (OddLater21.proof))).append
          ((OddLater22.proof).append
            ((OddLater23.proof).append
              (OddLater24.proof)))))).append
    (((((OddLater25.proof).append
            ((OddLater26.proof).append
              (OddLater27.proof))).append
          ((OddLater28.proof).append
            ((OddLater29.proof).append
              (OddLater30.proof)))).append
        (((OddLater31.proof).append
            ((OddLater32.proof).append
              (OddLater33.proof))).append
          ((OddLater34.proof).append
            ((OddLater35.proof).append
              (OddLater36.proof))))).append
      ((((OddLater37.proof).append
            ((OddLater38.proof).append
              (OddLater39.proof))).append
          ((OddLater40.proof).append
            ((OddLater41.proof).append
              (OddLater42.proof)))).append
        (((OddLater43.proof).append
            ((OddLater44.proof).append
              (OddLater45.proof))).append
          ((OddLater46.proof).append
            ((OddLater47.proof).append
              (OddLater48.proof))))))

end
end MandelbrotArea.Periods.RadialSum.Candidate.Grid.Blocks.Fast.OddLater

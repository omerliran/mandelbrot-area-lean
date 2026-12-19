module

public import MandelbrotArea.RadialSumCandidateGridTwice1
public import MandelbrotArea.RadialSumCandidateGridTwice2
public import MandelbrotArea.RadialSumCandidateGridTwice3
public import MandelbrotArea.RadialSumCandidateGridTwice4
public import MandelbrotArea.RadialSumCandidateGridPreEight1
public import MandelbrotArea.RadialSumCandidateGridPostEight1
public import MandelbrotArea.RadialSumCandidateGridPostEight2
public import MandelbrotArea.RadialSumCandidateGridPostEight3
public import MandelbrotArea.RadialSumCandidateGridPostEight4
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Disjoint packets for twice odd periods and multiples of eight
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Blocks

public theorem twice_packet :
    Selected once (fun _ ↦ True) 6
      (-7770675568902916283677847627294075626569627356208558085007249638955617140820833992704)
      (888791461570876669112994735166456738592665730673225239782396682537405985765668765543) 2349775753 := by
  have q := adaptive_sound 6
  exact (((Twice1.proof q).append
    (Twice2.proof q)).append
    (Twice3.proof q)).append
    (Twice4.proof q)

public theorem preeight_packet :
    Selected eight (fun _ ↦ True) 6
      (-7770675568902916283677847627294075626569627356208558085007249638955617140820833992704)
      (-2684808028560983794818153516488885929208418789973948701640226587605052992956920751862) 3323281 := by
  have q := adaptive_sound 6
  exact PreEight1.proof q

public theorem posteight_packet :
    Selected eight (fun _ ↦ True) 6
      (-2683889321138875534400479909716330166633750053668302983815504236199008525634671340782)
      (875228400621354980563469833948961977505228349127141472930436064329240001771532264417) 923422859 := by
  have q := adaptive_sound 6
  exact (((PostEight1.proof q).append
    (PostEight2.proof q)).append
    (PostEight3.proof q)).append
    (PostEight4.proof q)

private def realCenter : Seed := ⟨7,⟨-2683889321138875534400479909716336152944456561046655946108579042094257036334367370478,0⟩,167745468⟩

private theorem real_packet :
    Selected eight (fun _ ↦ True) 6
      (-2684808028560983794818153516488885929208418789973948701640226587605052992956920751862)
      (-2683889321138875534400479909716330166633750053668302983815504236199008525634671340782) 83872734 := by
  exact single (u:=realCenter) (adaptive_sound 6) (by decide +kernel)

public theorem eight_packet :
    Selected eight (fun _ ↦ True) 6
      (-7770675568902916283677847627294075626569627356208558085007249638955617140820833992704)
      (875228400621354980563469833948961977505228349127141472930436064329240001771532264417) 1010618874 :=
  (preeight_packet.append real_packet).append posteight_packet

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum

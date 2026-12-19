module

public import MandelbrotArea.RadialSumCandidateCubicGram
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
# Integer evaluation of the partial area of all three cubic components
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Cubic

open Three Reversion

@[expose] public def scale (n : ℕ) := 27*184^n*n.factorial
@[expose] public def quad (n : ℕ) := 3*(beta n)^2+15*(gamma n)^2
@[expose] public def lin (n : ℕ) := 33*(gamma n)^2-30*(beta n)*(gamma n)

@[expose] public def collect (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (184*((n:ℤ)+1))^2 * collect F n + ((n:ℤ)+1)*F (n+1)

public theorem mass (l : Label) (n : ℕ) :
    (scale (n+1):ℝ)^2*l.mass n =
      π*(n+1:ℝ) * ‖beta (n+1)*base l + gamma (n+1)*partner (base l)‖^2 := by
  rw [Label.mass,← l.branch_coeff,← coefficient]
  have e : (27*184^(n+1)*((n+1).factorial:ℂ)) = (scale (n+1):ℂ) := by
    simp [scale]
  rw [e,norm_mul,Complex.norm_natCast]
  ring

public theorem period_term {t : ℝ} (ht : t^3+15*t=11) (n : ℕ) :
    (scale (n+1):ℝ)^2*(∑ l : Label, l.mass n) = π*(n+1:ℝ) *
      ((quad (n+1):ℝ)*(t^2+10)+(lin (n+1):ℝ)*t) := by
  have e := gram ht (beta (n+1)) (gamma (n+1))
  push_cast at e
  rw [Finset.mul_sum]
  simp_rw [mass]
  rw [← Finset.mul_sum,e,quad,lin]
  push_cast
  ring

public theorem partial_area {t : ℝ} (ht : t^3+15*t=11) (n : ℕ) :
    (scale n:ℝ)^2 * Label.partialArea n =
      π*((collect quad n:ℝ)*(t^2+10)+(collect lin n:ℝ)*t) := by
  induction n with
  | zero => simp [Label.partialArea,collect]
  | succ n ih =>
    have s : Label.partialArea (n+1) = Label.partialArea n + ∑ l : Label, l.mass n := by
      simp [Label.partialArea,Finset.sum_range_succ,Finset.sum_add_distrib]
    have v : (scale (n+1):ℝ)^2 = (184*((n:ℝ)+1))^2*(scale n:ℝ)^2 := by
      simp only [scale,Nat.factorial_succ,pow_succ]
      push_cast
      ring
    rw [s,mul_add,period_term ht,v,mul_assoc,ih,collect,collect]
    push_cast
    ring

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
public theorem certificate :
    collect quad 18 =
      162413270178676333674680684677082113993790001359718045815631319799296546474605160073554920454471989413806080000000 ∧
    collect lin 18 =
      184580519351475929451922724223585952984899459206271426268171484398163590820270229487628722161211939718430720000000 ∧
    scale 18 ^2 =
      102058973796065550459921515454513707970022816717410189969844039273809297068852003349877233503227564868895768576000000 := by
  decide +kernel

end Candidate.Cubic

end
end MandelbrotArea.Periods.RadialSum

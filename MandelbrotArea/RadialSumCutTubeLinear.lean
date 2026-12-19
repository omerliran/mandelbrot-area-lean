module

public import MandelbrotArea.RadialSumCutTubeLimit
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
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Linearity and almost-everywhere invariance of the integrated jump
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cut

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ} {r s M : ℝ}

namespace Tube

variable {t h : ℝ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {X D : α → ℂ}

namespace Recovers

public theorem congr (u : Recovers f t a) (e : f =ᵐ[volume] g) : Recovers g t a := by
  have y (c : ℂ) (r : ℝ) : (fun z ↦ z * f (z+c)) =ᵐ[volume.restrict (ball 0 r)]
      (fun z ↦ z * g (z+c)) := by
    apply ae_restrict_of_ae
    filter_upwards [(measurePreserving_add_right volume c).quasiMeasurePreserving.ae e] with z d
    exact congrArg (z * ·) d
  refine ⟨fun c r ↦ (u.integrable c r).congr (y c r),u.result.congr'
    (Eventually.of_forall fun n ↦ ?_)⟩
  have k (c : ℂ) (r : ℝ) : disk f c r = disk g c r := integral_congr_ae (y c r)
  simp only [integral,shell,k]

public theorem scale (u : Recovers f t a) (c : ℂ) :
    Recovers (fun z ↦ c*f z) t (c*a) := by
  have e (w : ℂ) (r : ℝ) :
      disk (fun z ↦ c*f z) w r = c * disk f w r := by
    simp only [disk,mul_left_comm _ c,integral_const_mul]
  refine ⟨fun w r ↦ ?_,(u.result.const_mul c).congr' (Eventually.of_forall fun n ↦ ?_)⟩
  · simp only [mul_left_comm _ c]
    exact (u.integrable w r).integrable.const_mul _
  simp only [integral,shell,e,mul_sub,←mul_div_assoc]

public theorem add (u : Recovers f t a) (v : Recovers g t b) :
    Recovers (fun z ↦ f z+g z) t (a+b) := by
  have e (w : ℂ) (r : ℝ) :
      disk (fun z ↦ f z+g z) w r = disk f w r+disk g w r := by
    simp only [disk,mul_add,integral_add (u.integrable w r).integrable (v.integrable w r).integrable]
  refine ⟨fun w r ↦ ?_,(u.result.add v.result).congr' (Eventually.of_forall fun n ↦ ?_)⟩
  · simp only [mul_add]
    exact (u.integrable w r).integrable.add (v.integrable w r).integrable
  simp only [integral,shell,e]
  ring

public theorem sub (u : Recovers f t a) (v : Recovers g t b) :
    Recovers (fun z ↦ f z-g z) t (a-b) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using u.add (v.scale (-1))

public theorem zero (t : ℝ) : Recovers (fun _ ↦ 0) t 0 := by
  constructor
  · intro c r
    simp
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
  simp [integral,shell,disk]

public theorem sum {ι : Type*} {F : ι → ℂ → ℂ} {b : ι → ℂ}
    (S : Finset ι) (d : ∀ i ∈ S, Recovers (F i) t (b i)) :
    Recovers (fun z ↦ ∑ i ∈ S, F i z) t (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero t
  | @insert i S h ih =>
    simp only [Finset.sum_insert h]
    exact (d _ (Finset.mem_insert_self _ _)).add
      (ih fun j y ↦ d j (Finset.mem_insert_of_mem y))

end Recovers

end Tube

end TracePair.Cut

end
end MandelbrotArea.Periods.RadialSum

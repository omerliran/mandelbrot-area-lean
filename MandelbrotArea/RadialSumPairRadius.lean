module

public import MandelbrotArea.RadialSumPairPolynomial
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
# The unweighted radial sum via largest roots of rational polynomials
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

open scoped Classical

public lemma per_period (p : ℕ) : HasSum (contribution p) (area p / π) := by
  have a : HasSum (fun k ↦ ∑ U ∈ Collar.block p, centerTerm (central U) k)
      (∑ U ∈ Collar.block p, volume.real U.val) :=
    hasSum_sum (f:=fun U ↦ centerTerm (central U)) (fun U _ ↦ Collar.area_sum U)
  rw [Collar.area_block]
  refine (a.div_const π).congr_fun fun k ↦ ?_
  rw [contribution,size,Finset.mul_sum,← Finset.sum_attach (Collar.block p),Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [centerTerm,column]
  field_simp

public lemma contribution_nonneg (p k : ℕ) : 0 ≤ contribution p k :=
  mul_nonneg (Nat.cast_nonneg _) (size_nonneg _)

public theorem contribution_total :
    HasSum (uncurry contribution) (volume.real attracting / π) := by
  have t : HasSum (fun p ↦ area p / π) (volume.real attracting / π) := by
    have h : HasSum area (volume.real attracting) := by
      refine Affine.component_total.tsum_fiberwise period |>.congr_fun fun p ↦ ?_
      rw [Collar.area_block,tsum_subtype (f:=fun U : ↑components ↦ volume.real U.val),tsum_eq_sum (s:=Collar.block p)]
      · exact Finset.sum_congr rfl fun U h ↦
          (indicator_of_mem (show U ∈ period ⁻¹' {p} from Collar.mem_block.mp h) (fun U ↦ volume.real U.val)).symm
      exact fun U h ↦ indicator_of_notMem
        (show U ∉ period ⁻¹' {p} from mt Collar.mem_block.mpr h) _
    exact h.div_const π
  have h : Summable (uncurry contribution) := by
    refine (summable_prod_of_nonneg fun i ↦ contribution_nonneg i.1 i.2).mpr ?_
    exact ⟨fun p ↦ (per_period p).summable,t.summable.congr fun p ↦
      (per_period p).tsum_eq.symm⟩
  exact h.hasSum_iff.mpr ((h.hasSum.prod_fiberwise per_period).unique t)

/-- Only a greatest real root test. The polynomial is monic and has
rational coefficients by `equation_monic` and `coefficients_rational`. -/
public def Peak (s : Finset (ℕ × ℕ)) (x : ℝ) : Prop :=
  IsGreatest {y : ℝ | (equationAt s).eval (y:ℂ) = 0} x

public theorem peak (s : Finset (ℕ × ℕ)) : Peak s (sectionSum s) := by
  refine ⟨(root_peak s).1,fun x e ↦ ?_⟩
  have t := (root_peak s).2 (x:ℂ) e
  rw [Complex.norm_real,Real.norm_eq_abs] at t
  exact (le_abs_self _).trans t

public theorem radial_limit {F : Finset (ℕ × ℕ) → ℝ} (h : ∀ s, Peak s (F s)) :
    Tendsto (fun s ↦ -2*(π:ℂ)*(F s : ℂ)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have e : F = sectionSum := funext fun s ↦ (h s).unique (peak s)
  have t : Tendsto sectionSum atTop (𝓝 (volume.real attracting / π)) := contribution_total
  have d := moment_zero
  simp only [moment,pow_zero,one_mul] at d
  rw [e,d]
  convert (Complex.continuous_ofReal.continuousAt.tendsto.comp t).const_mul (-2*(π:ℂ)) using 2
  · rfl
  push_cast
  field_simp

end TracePair

end
end MandelbrotArea.Periods.RadialSum

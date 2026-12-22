module

public import MandelbrotArea.ParameterLossTail
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Subsquare-root growth from uniform cutoff families
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

public lemma root_atTop : Tendsto (fun i : ℕ ↦ √(i:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

public theorem decays (pa : ∀ i, 0 ≤ a i)
    (v : ∀ q : ℕ, ∃ e : ℕ → ℝ, Summable e ∧ (∀ i, 0 ≤ e i) ∧
      ∀ᶠ i in atTop, a (i+1) ≤ a i +
        2*(1/(((q:ℝ)+1)*√(i+1))) + √(i+1)*e i) :
    Tendsto (fun i : ℕ ↦ a i / √i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have p : 0 < ε/3 := by positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (4/(ε/3))
  have sq : 4/((q:ℝ)+1) < ε/3 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ p).mp hq]
  obtain ⟨b,s,u,e⟩ := v q
  obtain ⟨k,hk⟩ := eventually_atTop.mp e
  obtain ⟨m,hm,sm⟩ := ((eventually_ge_atTop k).and
    ((tendsto_sum_nat_add b).eventually (gt_mem_nhds p))).exists
  have t : Tendsto (fun n : ℕ ↦ a m / √n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_atTop
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0,
    t.eventually (gt_mem_nhds p)] with n mn hn tn
  have r : 0 < √(n:ℝ) := by positivity
  have d := telescope (a:=a) (L:=(q:ℝ)+1) (by positivity) s u
    (fun i hi ↦ hk i (hm.trans hi)) mn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (pa n) r.le),div_lt_iff₀ r]
  change ∑' i, b (i+m) < ε/3 at sm
  change a m / √n < ε/3 at tn
  linarith only [d, (div_lt_iff₀ r).mp tn,
    mul_lt_mul_of_pos_right sq r, mul_lt_mul_of_pos_right sm r]
end Loss
end
end MandelbrotArea.Periods

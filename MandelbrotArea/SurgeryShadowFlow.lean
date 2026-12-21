module

public import MandelbrotArea.SurgeryShadowBound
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
/-!
# Uniform control from any starting time
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}

@[expose] public def Follows (G E Z : ℕ → ℂ) (j n : ℕ) : Prop :=
  ∀ i, j ≤ i → i < n → Z (i+1) = Z i+G i*(Z i)^2+E i

public theorem follow (h : Bounds G E n) (f : Follows G E Z j n)
    (e : ‖Z j‖ ≤ 1/32) (a : j ≤ i) (b : i ≤ n) :
    ‖Z i‖ ≤ 1/8 ∧ ‖straight (primitiveSum G i) (Z i)‖ ≤ 2*‖Z j‖+cost G E i := by
  induction i, a using Nat.le_induction with
  | base =>
    exact ⟨by linarith only [e],(enter (h.signed _ b) (by linarith only [e])).trans
      (le_add_of_nonneg_right (cost_nonneg _ _ _))⟩
  | succ i v ih =>
    obtain ⟨p,q⟩ := h.single b
    obtain ⟨u,w⟩ := ih (by omega)
    have J := f i v b
    have A := one J p u q
    have X : primitiveSum G (i+1) = primitiveSum G i+G i := Finset.sum_range_succ _ _
    have Y : cost G E (i+1) = cost G E i+(4*‖E i‖+‖G i‖^2/256) :=
      Finset.sum_range_succ _ _
    have k := advance J p u A (h.signed i (by omega)) (by rw [← X];exact h.signed _ b)
    have m : ‖straight (primitiveSum G (i+1)) (Z (i+1))‖ ≤ 2*‖Z j‖+cost G E (i+1) := by
      rw [X,Y]
      linarith only [w,k,norm_sub_norm_le (straight (primitiveSum G i+G i) (Z (i+1)))
        (straight (primitiveSum G i) (Z i))]
    exact ⟨decode h b A m e,m⟩

public theorem tight (h : Bounds G E n) (f : Follows G E Z 0 n)
    (e : ‖Z 0‖ ≤ 1/1024) (b : i ≤ n) : ‖Z i‖ ≤ 1/64 := by
  obtain ⟨u,w⟩ := follow h f (by linarith only [e]) (Nat.zero_le i) b
  have a : ‖straight (primitiveSum G i) (Z i)‖ ≤ 5/512 := by
    linarith only [w,h.small b,e]
  linarith only [leave (h.signed _ b) (by linarith only [u]) a (by norm_num),u]
end Shadow

end
end MandelbrotArea.Periods.Surgery

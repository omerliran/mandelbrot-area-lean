module

public import MandelbrotArea.SurgeryRotationExponential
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

/-!
# An absolutely summable rotation multiplier at every level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase

variable {c t x y z w : ℂ} {n i j k m q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ}


@[expose] public def change (c t : ℂ) (n : ℕ) := -rotationTerm c 1 t n

@[expose] public def multiplier (c t : ℂ) := expRow (change c t)

public lemma change_sum (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) : Summable (change c t) :=
  (rotation_converges s v (le_of_eq (norm_one (α:=ℂ))) b h).neg

public theorem multiplier_sum (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) : Summable (multiplier c t) :=
  expRow_sum (change_sum s v b h)

public lemma change_value (s : InfiniteReturns c) (b : ‖t‖ = 1) (a : ‖z‖ < 1) :
    analyticSum (change c t) z = logarithm c (t*z)-logarithm c z := by
  have g := (log_series s).2.2
  have u := (g (t*z) (mem_ball_zero_iff.mpr (by rwa [norm_mul,b,one_mul]))).sub
    (g z (mem_ball_zero_iff.mpr a))
  apply HasSum.tsum_eq
  refine u.congr_fun fun i ↦ ?_
  simp only [change,rotationTerm,mul_one,one_pow,one_mul,mul_pow]
  ring

public theorem multiplier_value (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) (a : ‖z‖ < 1) :
    analyticSum (multiplier c t) z * determinant c z = determinant c (t*z) := by
  have f := (log_series s).2.1
  rw [multiplier,expRow_value (change_sum s v b h) a.le,change_value s b a,
    f _ (mem_ball_zero_iff.mpr a),f (t*z) (mem_ball_zero_iff.mpr (by rwa [norm_mul,b,one_mul])),
    ← Complex.exp_add,sub_add_cancel]
end Phase

end
end MandelbrotArea.Periods.Susceptibility

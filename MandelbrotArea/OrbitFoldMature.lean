module

public import MandelbrotArea.OrbitFoldGap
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
# A finite lookback suffices for short lags
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

namespace Control

variable (ctl : Control c k δ B a u v R)
include ctl

/-- For each bounded range of lags it suffices to inspect the last
H₀ steps, even when the record is much older. -/
public lemma mature (p : ℕ) :
    ∃ H₀ : ℕ, ∀ i n l : ℕ, 0 < l → l ≤ p →
      RecordAt (score c a i) (n+H₀) →
      Safe c k δ u R (i+n) H₀ l →
      R < dist (critical (i+(n+H₀)) c) (critical (i+(n+H₀)+l) c) := by
  obtain ⟨ε,e,t⟩ := gap ctl.returns p
  have w := one_lt_pow₀ ctl.slack (Nat.succ_ne_zero k)
  obtain ⟨H₀,z⟩ := pow_unbounded_of_one_lt (R/ε) w
  refine ⟨H₀,fun i n l d b h Z ↦ ?_⟩
  by_contra! f
  have r : Safe c k δ u R i (n+H₀) l := by
    intro j m A D
    by_cases jn : n ≤ j
    · have T := Z (j-n) m (by omega)
      rw [show i+n+(j-n)=i+j by omega] at T
      exact T D
    have q : H₀ ≤ m := by omega
    have X := (div_lt_iff₀' e).mp (z.trans_le (pow_le_pow_right₀ w.le q))
    exact False.elim (not_le_of_gt X
      ((mul_le_mul_of_nonneg_right (t (i+j+1) l d b)
        (pow_nonneg (zero_lt_one.trans w).le m)).trans D))
  have q := ctl.shorten h dist_nonneg (ctl.backward h r f)
  exact not_le_of_gt ((div_lt_iff₀' e).mp z)
    ((mul_le_mul_of_nonneg_right (t (i+n) l d b)
      (pow_nonneg (zero_lt_one.trans w).le H₀)).trans q)

end Control
end OrbitFold
end
end MandelbrotArea.Periods

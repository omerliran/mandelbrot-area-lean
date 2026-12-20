module

public import MandelbrotArea.SurgeryRootFloorMovingError
public import MandelbrotArea.SurgeryRootFloorSublevelZero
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

/-!
# Scale of the inverse estimate
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


/-- Constants for the inverse step. The dimensionless quantity
δ measures the size of the terminal sum relative to the mass. -/
public lemma inverse_scale {W G : ℝ} (p : 0 < δ) (e : δ ≤ 1)
    (w : 0 < W) (u : 0 < d) (k : 32 ≤ K) (g : 1 ≤ G)
    (v : 16*K*G*d ≤ δ^2*r^2) :
    3*G*d/(δ*W) < r^2/(K*W) ∧ 2*d ≤ r^2/32 ∧
      ∀ t : ℝ, t ≤ 3*d/(δ*W) → K*W/r^2*(2*d+W*t) ≤ δ*W/3 := by
  have l : 0 < K := by linarith only [k]
  have j := one_pos.trans_le g
  have R := pos_of_mul_pos_right ((show 0 < 16*K*G*d by positivity).trans_le v)
    (sq_nonneg δ)
  have V : 16*K*d ≤ δ^2*r^2 := (show 16*K*d ≤ 16*K*G*d by
    linarith only [mul_le_mul_of_nonneg_right g (mul_pos l u).le]).trans v
  refine ⟨?_,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    apply (mul_lt_mul_iff_left₀ w).mp
    apply (mul_lt_mul_iff_left₀ p).mp
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg W),
      mul_le_mul_of_nonneg_right e (show 0 ≤ K*G*d*W^2 by positivity),
      show 0 < K*G*d*W^2 by positivity]
  · linarith only [V,u,mul_le_mul_of_nonneg_right k u.le,
      mul_le_mul_of_nonneg_right (pow_le_one₀ p.le e (n:=2)) R.le]
  intro t T
  rw [le_div_iff₀ (mul_pos p w)] at T
  rw [div_mul_eq_mul_div,div_le_iff₀ R]
  apply (mul_le_mul_iff_left₀ p).mp
  linarith only [mul_le_mul_of_nonneg_right T (mul_pos l w).le,
    mul_le_mul_of_nonneg_right e (show 0 ≤ K*W*d by positivity),
    mul_le_mul_of_nonneg_right V w.le,show 0 < K*d*W by positivity]

end
end MandelbrotArea.Periods.Surgery.RootFloor

module

public import MandelbrotArea.SurgeryRootFloorShadowFloor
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
# Uniform separation of preimages at unequal depths
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Renorm.Expansion Renorm.Julia Renorm.Contraction
variable {u v b t : ℝ} {h q l : ℕ}

/-- Separation is uniform in the parameter outside the attracting
locus in M and independent of the earlier of the two depths. -/
public lemma separate_depth (s : c ∈ exceptional) (w : j < n)
    (u : (quad c)^[n] x = 0) (v : (quad c)^[j] y = 0) :
    1 ≤ 6*(4:ℝ)^n*dist x y := by
  rw [show n=n-j+j by omega,iterate_add_apply] at u
  have P := preimage_floor s (Nat.sub_pos_of_lt w) u
  have b : 1 ≤ (4:ℝ)^(n-j) := one_le_pow₀ (by norm_num)
  have f : 0 ≤ (4:ℝ)^j*dist x y := by positivity
  rw [show n=n-j+j by omega,pow_add]
  rcases le_or_gt ((4:ℝ)^j*dist x y) 1 with e|e
  · have a := small_shadow (root_bounded s.1 v) le_rfl e
    rw [v,dist_zero_right] at a
    have t := a.trans (mul_le_mul_of_nonneg_left
      (show 1+4^j*dist x y ≤ 2 by linarith only [e]) f)
    linarith only [P,mul_le_mul_of_nonneg_left t (show 0 ≤ (4:ℝ)^(n-j) by positivity)]
  linarith only [e,mul_le_mul_of_nonneg_right b f]

public theorem after_prefix (s : c ∈ exceptional) (l : m ≤ j) (w : j < n)
    (u : (quad c)^[n] x = 0) (v : (quad c)^[j] y = 0) :
    1 ≤ 6*(4:ℝ)^(n-m)*dist ((quad c)^[m] x) ((quad c)^[m] y) := by
  apply separate_depth s (show j-m < n-m by omega)
  · rwa [← iterate_add_apply,Nat.sub_add_cancel (l.trans w.le)]
  rwa [← iterate_add_apply,Nat.sub_add_cancel l]

end
end MandelbrotArea.Periods.Surgery.RootFloor

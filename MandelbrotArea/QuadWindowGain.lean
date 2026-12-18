module

public import MandelbrotArea.QuadWindowAlone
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
# Uniqueness of the nearest center and the gain in distance
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Window
variable {H H' : ↑components}
open Contacts

public lemma closer (e : period H = n+1) (v : 0 < T) (r : 0 < R)
    (h : Disk (model n) (central H).val R g univ)
    (t : dist c (central H).val * jac H ≤ 2*A) (w : 4*(T+2)*A < R)
    (b : period H' ≤ n+1) (u : H' ≠ H) :
    (1+T)*dist c (central H).val < dist c (central H').val := by
  have q := separated e r h b u
  have j := dist_triangle (central H').val c (central H).val
  rw [dist_comm (central H').val c] at j
  apply lt_of_mul_lt_mul_right _ (jac_pos H).le
  linarith only [q,w,mul_le_mul_of_nonneg_right j (jac_pos H).le,
    mul_le_mul_of_nonneg_left t (show 0 ≤ T+2 by positivity)]

public lemma candidate (s : c ∉ attracting) (l : 0 < n) (e : period H = n+1)
    (v : 0 < T) (r : 0 < R) (h : Disk (model n) (central H).val R g univ)
    (t : dist c (central H).val * jac H ≤ 2*A) (w : 4*(T+2)*A < R) :
    closest c n = H ∧ T < gain c n := by
  have b := closest_spec c n
  have y : closest c n = H := by
    by_contra a
    have o := closer e v r h t w b.1 a
    linarith only [b.2 H e.le,o,mul_pos v (center_dist_pos s H)]
  have u := (closest_spec c (n-1)).1
  have k : closest c (n-1) ≠ H := by intro j; rw [j] at u; omega
  have d := closer e v r h t w (show period (closest c (n-1)) ≤ n+1 by omega) k
  refine ⟨y,?_⟩
  rw [gain,lt_sub_iff_add_lt,lt_div_iff₀ (proximity_pos s n),proximity,proximity,y,
    add_comm T]
  exact d

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

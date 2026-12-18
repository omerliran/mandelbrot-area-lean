module

public import MandelbrotArea.QuadRatioMass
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
# A finite transfer for the logarithmic derivative of an orbit value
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
namespace Ratio
open Punctures Prefix
open Pushforward (invDyn poles signed Sends)

@[expose] public def points (c : ℂ) (i : ℕ) := critical i c
@[expose] public def factor (c : ℂ) (i : ℕ) := dyn c i / critical i c
@[expose] public def field (c : ℂ) (i : ℕ) (z : ℂ) :=
  factor c i * poles i (points c) (invDyn c) z + ((critical i c)⁻¹ - velocity c i)/z

public lemma field_integrable (c : ℂ) (i : ℕ) : IntegrableOn (field c i) (ball 0 4) :=
  ((Pushforward.poles_integrable i _ _ 4).const_mul _).add (Pushforward.center _ _)

variable (g : Chain c n b) (l : i ≤ n)
include g l

public lemma orbit : Pushforward.Orbit c i (points c) (invDyn c) := by
  refine ⟨by simp [invDyn,dyn,Periods.orbit],fun i _ ↦ rfl,?_⟩
  intro j p
  have r := regular_deriv g.regular (show j+1 ≤ n+1 by omega)
  rw [dyn_succ] at r
  have w := left_ne_zero_of_mul r
  rw [points,invDyn,invDyn,dyn_succ,mul_inv,← mul_assoc,mul_inv_cancel₀ w,one_mul]

public lemma sum : signed i (invDyn c) = deriv (critical i) c / dyn c i := by
  unfold signed invDyn
  induction i with
  | zero => simp [critical,dyn,Periods.orbit]
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (by omega),param_succ,add_div,one_div]
    congr 1
    rw [div_eq_div_iff (regular_deriv g.regular (by omega))
      (regular_deriv g.regular (by omega)),dyn_succ]
    ring

public lemma send : Sends c (field c i)
    (fun z ↦ field c i z - drop (critical i c) z - velocity c i*(1/(z-c)-1/z)) := by
  have h := orbit g l
  have v := regular_deriv g.regular (show i ≤ n+1 by omega)
  have a : factor c i * signed i (invDyn c) = velocity c i := by
    rw [sum g l,factor,velocity]
    field_simp
  have d : factor c i * invDyn c i = (critical i c)⁻¹ := by
    rw [factor,invDyn]
    field_simp
  filter_upwards [h.transfer] with z t
  have e := h.error (quad c z)
  rw [show points c 0 = c by rfl,sub_self,add_zero,show points c i = critical i c by rfl] at e
  unfold field drop
  simp only [div_eq_mul_inv] at *
  linear_combination factor c i * t - (2*z)^2 * factor c i * e -
    (2*z)^2 * (quad c z - c)⁻¹ * a + (2*z)^2 * (quad c z-critical i c)⁻¹ * d

end Ratio

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

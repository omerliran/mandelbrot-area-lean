module

public import MandelbrotArea.QuadWindowFull
public import MandelbrotArea.ShapeAvoid
public import MandelbrotArea.PhysicalGrowth
public import MandelbrotArea.CenterGains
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
# Component slope and the metric size of a return branch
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
public lemma slope (e : period H = n+1) (r : 0 < R)
    (h : Disk (model n) (central H).val R g univ) :
    jac H * ‖deriv g 0‖ = 2 := by
  have u : (fun z ↦ dyn z (n+1)) ∘ g =ᶠ[𝓝 0] fun z ↦ (2:ℂ)*z := by
    filter_upwards [ball_mem_nhds _ r] with z a
    rw [comp_apply,relation,h.right z a]
  have k := u.deriv_eq
  have d : deriv (fun z ↦ (2:ℂ)*z) 0 = 2 := by
    simpa only [mul_one] using ((hasDerivAt_id' (𝕜:=ℂ) 0).const_mul (2:ℂ)).deriv
  rw [deriv_comp _ (dyn_analytic _ _).differentiableAt
    (h.analytic _ (mem_ball_self r)).differentiableAt,h.origin,Sublevel.simple (hit e),d] at k
  rw [jac,e,Nat.add_sub_cancel,← norm_mul,k,Complex.norm_two]

public lemma bounds (e : period H = n+1)
    (h : Disk (model n) (central H).val R g univ) (b : g (model n c) = c)
    (l : 8*‖model n c‖ < R) :
    dist c (central H).val * jac H ≤ 2*‖dyn c (n+1)‖ := by
  have a : 0 < R := lt_of_le_of_lt (by positivity) l
  have q := (physical_growth (z:=model n c) h.analytic h.injective (by rwa [dist_zero_right])).1
  rw [b,h.origin,dist_zero_right] at q
  rw [relation,norm_mul,Complex.norm_two]
  apply (mul_le_mul_of_nonneg_right q (jac_pos H).le).trans
  linarith only [congrArg (fun w : ℝ ↦ ‖model n c‖*w) (slope e a h)]

public lemma covered (e : period H = n+1) (r : 0 < R)
    (h : Disk (model n) (central H).val R g univ) :
    ball (central H).val (R/(2*jac H)) ⊆ g '' ball 0 R := by
  have t := koebe_quarter' h.analytic h.injective
  rw [h.origin] at t
  refine (ball_subset_ball ?_).trans t
  rw [div_le_iff₀ (mul_pos two_pos (jac_pos H))]
  linarith only [congrArg (fun w : ℝ ↦ R*w) (slope e r h)]

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

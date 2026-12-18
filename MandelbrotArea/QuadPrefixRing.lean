module

public import MandelbrotArea.QuadProbeDominance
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
# The logarithmic contribution outside a transported disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Prefix
open Punctures
@[expose] public def shell (d : ℝ) : ℂ → ℝ :=
  (ball (0:ℂ) d)ᶜ.indicator (fun z ↦ (‖z‖^2)⁻¹)

public lemma shell_integrable (p : 0 < d) (t : ℝ) : IntegrableOn (shell d) (ball 0 t) := by
  rw [shell,integrableOn_indicator_iff measurableSet_ball.compl.nullMeasurableSet,inter_comm]
  exact Pushforward.double_integrable p _

public lemma shell_nonnegative (d : ℝ) (z : ℂ) : 0 ≤ shell d z :=
  indicator_nonneg (fun _ _ ↦ by positivity) _

public lemma shell_bound (p : 0 < d) (k : d ≤ 5*‖a‖) :
    (∫ z in ball (0:ℂ) (4*‖a‖), shell d (z-a)) ≤ 2*π*Real.log (5*‖a‖/d) := by
  have s : ball (0:ℂ) (4*‖a‖) ⊆ ball a (5*‖a‖) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le z a).trans_lt (by linarith only [mem_ball_zero_iff.mp hz])
  refine (setIntegral_mono_set
    (Pushforward.shift_integrable a (shell_integrable p (5*‖a‖)))
    (Eventually.of_forall fun _ ↦ shell_nonnegative d _)
    (Eventually.of_forall fun _ m ↦ s m)).trans ?_
  rw [Pushforward.shifted,shell,setIntegral_indicator measurableSet_ball.compl]
  exact (Pushforward.double_mass p k).le

public lemma terminal_estimate (h : Tube c n r R B) (l : i ≤ n) (p : 0 < d)
    (y : d = r^2*‖dyn c i‖/4) (k : d ≤ 5*‖critical i c‖) :
    (∫ z in ball 0 (4*‖critical i c‖),
      ‖1/(z-critical i c)^2 - principal c i i r z‖) ≤ 2*π*Real.log (5*‖critical i c‖/d) := by
  have v : ball (0:ℂ) (4*‖critical i c‖) ⊆ ball (critical i c) (5*‖critical i c‖) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith only [mem_ball_zero_iff.mp hz])
  have w : IntegrableOn (fun z ↦ 1/(z-critical i c)^2 - principal c i i r z)
      (ball 0 (4*‖critical i c‖)) := by
    simpa only [pole,zero_div,add_zero] using h.pole_integrable_to l le_rfl 0 (4*‖critical i c‖)
  apply le_trans _ (shell_bound p k)
  apply setIntegral_mono_on w.norm
    ((Pushforward.shift_integrable _ (shell_integrable p _)).mono_set v) measurableSet_ball
  intro z _
  change ‖1/(z-critical i c)^2 - principal c i i r z‖ ≤ shell d (z-critical i c)
  rw [terminal]
  by_cases m : z ∈ patch c i r
  · rw [indicator_of_mem m,sub_self,norm_zero]
    exact shell_nonnegative _ _
  have q : z-critical i c ∈ (ball (0:ℂ) d)ᶜ := by
    intro e
    refine m (h.inner l ?_)
    rwa [mem_ball,dist_eq_norm,← y,← mem_ball_zero_iff]
  rw [indicator_of_notMem m,sub_zero,shell,indicator_of_mem q,norm_div,norm_one,norm_pow,one_div]

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

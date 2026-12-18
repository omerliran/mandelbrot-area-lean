module

public import MandelbrotArea.QuadWindowAround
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
# The first point on the small circle in a normalized inverse disk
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
public lemma radius (p : 0 < d) (h : d < A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z : ℂ, d ≤ ‖z‖ → ‖z‖ ≤ A →
      ∃ x : ℂ, ‖x‖ = d ∧ x ∈ ball z (ρ*‖z‖) := by
  have a := p.trans h
  let ρ := 1-d/(2*A)
  have y : d/(2*A) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨ρ,sub_pos.mpr y,sub_lt_self _ (by positivity),?_⟩
  intro z q m
  have b := p.trans_le q
  refine ⟨((d/‖z‖:ℝ):ℂ)*z,?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ b.ne']
  rw [mem_ball,dist_comm,dist_eq_norm,← one_sub_mul,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one b).mpr q)),sub_mul,one_mul,
    div_mul_cancel₀ _ b.ne']
  unfold ρ
  rw [sub_mul,one_mul]
  have t := mul_le_mul_of_nonneg_left m (show 0 ≤ d/(2*A) by positivity)
  have u : d/(2*A)*A = d/2 := by field_simp
  linarith only [t,u,p]

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

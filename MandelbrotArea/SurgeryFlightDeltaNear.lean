module

public import MandelbrotArea.SurgeryFlightDeltaFactor
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Integrating a simple-pole difference at its own scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightDelta

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open QuadTransfer.Bands.Test.Ratio (drop field)
open scoped Classical

variable {u : ℂ} {b b' : ℕ → ℂ} {d θ η ρ μ ν ι γ X T : ℝ}
variable {F G : ℂ → ℂ}

public lemma near (p : a ≠ 0) (q : u ≠ 0) (h : a ≠ u) (f : ‖a-u‖ ≤ ‖a‖/2) :
    (∫ z in ball 0 (4*‖a‖), ‖drop a z - drop u z‖) ≤
      ‖a-u‖/‖a‖ * (28*π+4*π*Real.log (3*‖a‖/‖a-u‖)) := by
  have v := norm_pos_iff.mpr p
  have y := norm_pos_iff.mpr q
  have w : ‖u‖ ≤ 2*‖a‖ := by
    linarith only [f,v,norm_sub_norm_le u a,norm_sub_rev u a]
  have w' : ‖a‖ ≤ 2*‖u‖ := by linarith only [f,norm_sub_norm_le a u]
  have b : ball (0:ℂ) (4*‖a‖) ⊆ ball u (6*‖a‖) := by
    intro z m
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith only [mem_ball_zero_iff.mp m,w])
  let Y := fun z ↦ ‖drop (a-u) z‖
  have g : IntegrableOn (fun z ↦ Y (z-u)) (ball u (6*‖a‖)) :=
    Pushforward.shift_integrable u (Ratio.integrable _ _).norm
  have j : (∫ z in ball 0 (4*‖a‖), Y (z-u)) ≤
      8*π+4*π*Real.log (3*‖a‖/‖a-u‖) := by
    refine (setIntegral_mono_set g (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ m ↦ b m)).trans ?_
    rw [Pushforward.shifted u _ Y]
    have W := Ratio.near (sub_ne_zero.mpr h) (show 2*‖a-u‖ ≤ 6*‖a‖ by linarith only [v,f])
    rw [show 6*‖a‖/(2*‖a-u‖) = 3*‖a‖/‖a-u‖ by ring] at W
    exact W
  have l : (∫ z in ball 0 (4*‖a‖), ‖drop u z‖) ≤ 20*π := by
    have r := Ratio.near q (show 2*‖u‖ ≤ 4*‖a‖ by linarith only [w])
    have x : 4*‖a‖/(2*‖u‖) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [w']
    have e := Real.log_le_sub_one_of_pos (by positivity : 0 < 4*‖a‖/(2*‖u‖))
    linarith only [r,mul_le_mul_of_nonneg_left e Real.pi_pos.le,
      mul_le_mul_of_nonneg_left x Real.pi_pos.le]
  have i : (∫ z in ball 0 (4*‖a‖), ‖drop a z - drop u z‖) ≤
      ∫ z in ball 0 (4*‖a‖), ‖a-u‖/‖a‖*(Y (z-u)+‖drop u z‖) :=
    setIntegral_mono_on ((Ratio.integrable _ _).sub (Ratio.integrable _ _)).norm
      (((g.mono_set b).add (Ratio.integrable _ _).norm).const_mul _)
      measurableSet_ball (fun z _ ↦ bound p q z)
  rw [integral_const_mul,integral_add (g.mono_set b) (Ratio.integrable _ _).norm] at i
  exact i.trans (mul_le_mul_of_nonneg_left (by linarith only [j,l]) (by positivity))

end FlightDelta

end
end MandelbrotArea.Periods.Surgery

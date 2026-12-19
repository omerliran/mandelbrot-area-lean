module

public import MandelbrotArea.SurgeryFlightDeltaNear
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
# A uniform logarithmic modulus for the error as two poles merge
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

@[expose] public def cost (d : ℝ) := d*(30*π+4*π*Real.log (3/d))

public theorem estimate (p : a ≠ 0) (q : u ≠ 0) (f : ‖a-u‖ ≤ ‖a‖/2) :
    (∫ z in ball 0 4, ‖drop a z-drop u z‖) ≤ cost (‖a-u‖/‖a‖) := by
  by_cases h : a = u
  · simp [h,cost]
  let T := max 4 (4*‖a‖)
  have v := norm_pos_iff.mpr p
  have j : 0 < 4*‖a‖ := by positivity
  have k : 4*‖a‖ ≤ T := le_max_right _ _
  have r : IntegrableOn (fun z ↦ ‖drop a z-drop u z‖) (ball 0 T) :=
    ((Ratio.integrable a T).sub (Ratio.integrable u T)).norm
  have g : (∫ z in ball 0 T \ ball 0 (4*‖a‖), ‖drop a z-drop u z‖) ≤
      ∫ z : ℂ in ball 0 T \ ball 0 (4*‖a‖), 4*‖a-u‖*(‖z‖^3)⁻¹ := by
    apply setIntegral_mono_on (r.mono_set sdiff_subset)
      ((Pushforward.triple_integrable j T).const_mul _) (measurableSet_ball.diff measurableSet_ball)
    intro z m
    exact far p q f (le_of_not_gt (mt mem_ball_zero_iff.mpr m.2))
  rw [setIntegral_sdiff measurableSet_ball r (ball_subset_ball k),integral_const_mul] at g
  have b := g.trans (mul_le_mul_of_nonneg_left (Pushforward.triple_mass j k) (by positivity))
  rw [show 4*‖a-u‖*(2*π/(4*‖a‖)) = ‖a-u‖/‖a‖*(2*π) by field_simp] at b
  have sub : ball (0:ℂ) 4 ⊆ ball 0 T := ball_subset_ball (le_max_left _ _)
  refine (setIntegral_mono_set r (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ m ↦ sub m)).trans ?_
  rw [cost,div_div_eq_mul_div]
  linarith only [b,near p q h f]

public theorem budget (g : Chain c n b) (l : i ≤ n) (m : j ≤ n)
    (v : ‖critical i c-critical j c‖ ≤ ‖critical i c‖/2) :
    Budget c (velocity c i - velocity c j)
      (fun z ↦ field c i z - field c j z)
      (cost (‖critical i c-critical j c‖/‖critical i c‖)) := by
  have p := regular_point g.regular l
  have q := regular_point g.regular m
  refine ⟨(Ratio.field_integrable _ _).sub (Ratio.field_integrable _ _),
    fun z ↦ drop (critical i c) z - drop (critical j c) z,
    (Ratio.integrable _ _).sub (Ratio.integrable _ _),?_,estimate p q v⟩
  filter_upwards [Ratio.send g l,Ratio.send g m] with z x y
  linear_combination x-y

end FlightDelta

end
end MandelbrotArea.Periods.Surgery

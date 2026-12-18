module

public import MandelbrotArea.QuadBandNormalize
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
# Retaining a nonzero parameter derivative in the annulus test
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

namespace Effective

/-- The regular part after dividing the independent variable by w
and the value by a. -/
@[expose] public def renorm (a w : ℂ) (H : ℂ → ℂ) (z : ℂ) := H (z/w) / a

public lemma equation (g : Chain c n b) (o : a ≠ 0) (p : w ≠ 0)
    (y : (1-critical n c*mass b n)*w = a) :
    normal (w^2/a) (renorm a w (germ c n b)) =
      fun z ↦ critical n c^2/a * form c n b (critical n c/w*z) := by
  funext z
  rw [show critical n c / w * z = critical n c * (z/w) by ring,
    show critical n c ^ 2 / a * form c n b (critical n c * (z/w)) =
      (critical n c ^ 2 * form c n b (critical n c * (z/w)))/a by ring,
    g.local_form,normal,renorm,show 1-critical n c*mass b n = a/w from (eq_div_iff p).mpr y]
  by_cases e : z = 0
  · simp [e]
  field_simp

public lemma rescale (q : u ≠ 0) (o : a ≠ 0) (p : w ≠ 0) (F : ℂ → ℂ) (t T : ℝ) :
    (∫ z in zone t T, Cutoff.loss (fun z ↦ u^2/a * F (u/w*z)) z) =
      ‖w^2/a‖ * ∫ z in zone (‖u/w‖*t) (‖u/w‖*T), Cutoff.loss F z := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (div_ne_zero q p)))
  rw [cost_scale (div_ne_zero q p),← mul_assoc]
  have d : ‖u^2/a‖ = ‖u/w‖^2*‖w^2/a‖ := by
    have j := norm_ne_zero_iff.mpr p
    simp only [norm_div,norm_pow]
    field_simp
  rw [d]

public theorem coordinate (g : Chain c n b) (k : a = germ c n b 0) (o : a ≠ 0)
    (p : w ≠ 0) (y : (1-critical n c*mass b n)*w = a)
    (e : 4096*‖w^2/a‖ ≤ t) (j : 1 ≤ t)
    (d : Punctures.Contacts.Deep c n R) (m : ℕ) (u : 8^m*t ≤ T) (l : T < ‖w‖*R)
    (s : ‖w^2/a‖ * (∫ z in zone (‖critical n c/w‖*t) (‖critical n c/w‖*T),
      Cutoff.loss (form c n b) z) < m*(7*π/1024)) :
    ∃ z ∈ ball (0:ℂ) R, ‖a‖*‖w‖^2*R^2 < (2048*T^3)*‖symmetric (germ c n b) z - a‖ := by
  have q := regular_point g.regular le_rfl
  have f : AnalyticOnNhd ℂ (renorm a w (germ c n b)) (ball 0 (‖w‖*R)) := fun z h ↦
    ((germ_analytic d q _ (preimage p h)).comp (f:=fun x ↦ x/w) analyticAt_id.div_const).div_const
  have v : renorm a w (germ c n b) 0 = 1 := by rw [renorm,zero_div,← k,div_self o]
  have i := regular_zone (one_pos.trans_le j) (f.mono (closedBall_subset_ball l)) (w^2/a)
  have x : (∫ z in zone t T, Cutoff.loss (normal (w^2/a) (renorm a w (germ c n b))) z) <
      m*(7*π/1024) := by
    rw [equation g o p y,rescale q o p]
    exact s
  obtain ⟨z,h,b₀⟩ := growth j e f v m u l i x
  refine ⟨z/w,preimage p h,?_⟩
  have r : symmetric (renorm a w (germ c n b)) z - 1 =
      (symmetric (germ c n b) (z/w) - a)/a := by
    simp only [symmetric,renorm,neg_div]
    field_simp
  rw [r,norm_div,← mul_div_assoc,lt_div_iff₀ (norm_pos_iff.mpr o)] at b₀
  linarith only [b₀]

end Effective

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer

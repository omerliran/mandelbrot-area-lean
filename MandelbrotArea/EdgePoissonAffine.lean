module

public import MandelbrotArea.EdgePoissonBasic
import Mathlib.Tactic.Linarith

/-!
# Comparison with affine barriers for the Poisson integral
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Faber.Noise InnerProductSpace

variable {b z : ℂ} {R ε : ℝ} {h₁ : ℂ → ℝ}

/-- The Poisson integral preserves both affine bounds on the circle. -/
public theorem smooth_bound (i : z ∈ ball (0:ℂ) R) (l : ContinuousOn h₁ (sphere 0 R))
    {A k : ℝ} (m : ∀ w ∈ sphere 0 R, |h₁ w - k| ≤ ε + A * support R b w) :
    |smooth R h₁ z - k| ≤ ε + A * support R b z := by
  have lin : HarmonicOnNhd (fun w : ℂ => (w * conj b).re) (closedBall 0 R) :=
    fun _ _ => (analyticAt_id.mul analyticAt_const).harmonicAt_re
  have sup : HarmonicOnNhd (support R b) (closedBall 0 R) :=
    ((harmonicOnNhd_const (R^2)).sub lin).const_smul (c := 2)
  have bar : HarmonicOnNhd (fun w => ε + A * support R b w) (closedBall 0 R) :=
    (harmonicOnNhd_const ε).add (sup.const_smul (c := A))
  have lo : HarmonicOnNhd (fun w => k - (ε + A * support R b w)) (closedBall 0 R) :=
    (harmonicOnNhd_const k).sub bar
  have hi : HarmonicOnNhd (fun w => k + (ε + A * support R b w)) (closedBall 0 R) :=
    (harmonicOnNhd_const k).add bar
  have lower := smooth_mono i (lo.continuousOn.mono sphere_subset_closedBall) l
    (fun w a => by linarith only [(abs_le.mp (m w a)).1])
  have upper := smooth_mono i l (hi.continuousOn.mono sphere_subset_closedBall)
    (fun w a => by linarith only [(abs_le.mp (m w a)).2])
  rw [reproduce i lo] at lower
  rw [reproduce i hi] at upper
  exact abs_le.mpr ⟨by linarith only [lower], by linarith only [upper]⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

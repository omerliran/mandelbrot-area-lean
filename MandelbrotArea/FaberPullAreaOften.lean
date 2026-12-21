module

public import MandelbrotArea.FaberPullAreaTail
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fixed inverse radii at arbitrarily late times for almost every bounded orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Susceptibility (tree at_zero)
open Periods.Distortion (ball_area)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- For area-almost every bounded orbit there are arbitrarily long
univalent pullbacks on disks of fixed positive radius. -/
public theorem frequent (a : Regular c) :
    ∀ᵐ x ∂volume.restrict (body c), Frequent c x := by
  obtain ⟨K,b,h⟩ := uniform_area a
  have v : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (K * (Real.sqrt r * ∑' j, cost c j)))
      (𝓝[>] 0) (𝓝 0) := by
    have d := (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_sqrt.mul continuous_const)) :
        Continuous (fun r : ℝ ↦ ENNReal.ofReal (K * (Real.sqrt r * ∑' j, cost c j))))
    simpa [comp_def] using d.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  rw [ae_restrict_iff' (body_compact a.mem).measurableSet,ae_iff]
  refine le_antisymm (ge_of_tendsto v ?_) bot_le
  filter_upwards [self_mem_nhdsWithin] with r p
  exact (measure_mono (no_disk c p)).trans (tail_bound a p b h)

public theorem typical_frequent : ∀ᵐ θ ∂volume.restrict angles,
    ∀ᵐ x ∂volume.restrict (body (land θ)), Frequent (land θ) x :=
  typical.mono fun _ a ↦ frequent a
end
end MandelbrotArea.Faber.Pull

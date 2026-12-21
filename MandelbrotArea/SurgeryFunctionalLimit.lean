module

public import MandelbrotArea.SurgeryFunctionalAction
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A single limit for all admissible tests
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
namespace Obstruction
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public abbrev tailFilter : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

public abbrev limitValue (c : ℂ) (N : ℕ → ℕ) (S : ℕ → Finset (ℕ × ℕ)) (a : ℕ → ℂ) :=
  tailFilter.limUnder (fun n ↦ action c (S n) (N n) a)

public theorem action_limit (e : 0 < δ) (h : Witness c δ N S) (u : Admissible c a) :
    Tendsto (fun n ↦ action c (S n) (N n) a) tailFilter (𝓝 (limitValue c N S a)) := by
  obtain ⟨R,v⟩ := u
  have g : ∀ᶠ n in tailFilter, action c (S n) (N n) a ∈ closedBall 0 (|R|/δ) := by
    filter_upwards [(h.late.eventually v).filter_mono (Ultrafilter.of_le _)] with n k
    rw [mem_closedBall,dist_zero_right]
    exact action_bound e h (k.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (weights_pos _ _).le)) (abs_nonneg _)
  obtain ⟨y,_,G⟩ := (isCompact_closedBall (0:ℂ) (|R|/δ)).ultrafilter_le_nhds
    ((Ultrafilter.of (atTop : Filter ℕ)).map fun n ↦ action c (S n) (N n) a)
    (le_principal_iff.mpr g)
  exact tendsto_nhds_limUnder ⟨y,G⟩
end Obstruction
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility

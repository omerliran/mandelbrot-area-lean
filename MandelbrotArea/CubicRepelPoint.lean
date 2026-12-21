module

public import MandelbrotArea.CubicRepelIsolated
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

/-!
# Commutation forces a common periodic point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Repel

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}
open Gap.Rotor Gap.RigidReturn.Extension Gap.RigidReturn.Sweep.NearlyNeutral
variable {h J₀ : ℕ} {ρ ν : ℝ}

open Gap.RigidReturn.Sweep
variable {M₀ : ℕ}

public lemma tolerance (t : 1 ≤ T) (p : 0 < ρ) (a : 0 < α) (u : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ α/32 ∧ (9+8*(T+1))*d < ρ ∧
      d ≤ δ/2 ∧ 544*d ≤ α*(δ/2) := by
  have v : 0 < 9+8*(T+1) := by linarith
  let d := min (min 1 (α/32)) (min (ρ/2/(9+8*(T+1))) (min (δ/2) (α*(δ/2)/544)))
  have D : 0 < d := by unfold d; positivity
  have A : d ≤ min 1 (α/32) := min_le_left ..
  have B : d ≤ ρ/2/(9+8*(T+1)) := (min_le_right ..).trans (min_le_left ..)
  have C : d ≤ min (δ/2) (α*(δ/2)/544) := (min_le_right ..).trans (min_le_right ..)
  exact ⟨d,D,A.trans (min_le_left ..),A.trans (min_le_right ..),
    ((le_div_iff₀' v).mp B).trans_lt (half_lt_self p),C.trans (min_le_left ..),
    (le_div_iff₀' (by norm_num : (0:ℝ)<544)).mp (C.trans (min_le_right ..))⟩

public theorem same_point (s : InfiniteReturns c) (H : Base c k L)
    (I : Isolated c x h L T ρ ε) (a : 0 < α) (p : 0 < d) (b : d ≤ 1)
    (v : d ≤ α/32) (w : (9+8*(T+1))*d < ρ) (y : d ≤ δ/2) (z : 544*d ≤ α*(δ/2))
    (U : Rotor.Balanced c k i m L (T+1) κ d α)
    (u : dist (critical m c) x ≤ d*L^2) :
    (quad c)^[i-m] x = x ∧ ‖mulAt c x (i-m)‖ ≤ 1+δ := by
  obtain ⟨Q,W⟩ := control s H a p b v U u
  have D := le_of_mul_le_mul_left (W.trans z) a
  refine ⟨I.single _ (mem_ball.mpr (Q.trans_lt
    (mul_lt_mul_of_pos_right w (sq_pos_of_pos H.pos)))) (fix_image I.fixed _),?_⟩
  rw [dist_eq_norm] at D
  linarith only [D,y,(U.ratio s).1,norm_sub_norm_le (mulAt c x (i-m))
    (mulAt c (critical m c) (i-m))]
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

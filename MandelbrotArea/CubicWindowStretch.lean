module

public import MandelbrotArea.CubicWindowTranslate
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
# All fixed extensions at an expanding collision
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace WindowLaw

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


open Ordered Ordered.Flatness

public theorem stretch (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m N : ℕ) (p : 0 < R) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η d →
      (Moment.visits c k j (Moment.point c k i) R).card ≤ N →
      ∃ P : ℝ, 0 < P ∧ proximity c j * P ≤ ε ∧ Past c k (k+m*(k+1-i)) P := by
  obtain ⟨A,g,H⟩ := beyond s f b t e m N p
  have y := Real.log_nonneg g
  have v : 0 < 2+2*Real.log A := by positivity
  obtain ⟨d,a,F⟩ := H _ (div_pos u v)
  refine ⟨d,a,?_⟩
  intro k i j h J Y
  obtain ⟨l,L,X,P,q,z,G⟩ := F h J Y
  refine ⟨_,mul_pos v q,?_,fun n r ↦ translate s g X ((Nat.le_add_right _ _).trans L) q G
    n (r.trans L)⟩
  rw [mul_left_comm]
  exact (le_div_iff₀' v).mp z

/-- Fixed expansion removes the local count hypothesis. -/
public theorem expanding (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (w : 0 < σ) (m : ℕ) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η d →
      (1+σ)*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ →
      ∃ P : ℝ, 0 < P ∧ proximity c j * P ≤ ε ∧ Past c k (k+m*(k+1-i)) P := by
  obtain ⟨R,p,N,F⟩ := Repel.count b t w e
  obtain ⟨r,v,H⟩ := stretch s f b t e m N p u
  refine ⟨min R r,lt_min p v,?_⟩
  intro k i j h J W
  exact H h (J.relax (min_le_right ..)) ((Finset.card_le_card (Shift.early J.last)).trans
    (F s h (J.relax (min_le_left ..)) W))
end WindowLaw

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

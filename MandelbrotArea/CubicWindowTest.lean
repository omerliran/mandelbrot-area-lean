module

public import MandelbrotArea.CubicWindowStretch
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
# A coverage test using a later time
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

public theorem coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (w : 0 < σ) (m : ℕ) (u : 0 < ε)
    (H : ∀ d : ℝ, 0 < d → ∃ k i j : ℕ, Shielded c k B ∧ Revisit c k i j T η d ∧
      (1+σ)*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ ∧
      ∃ n ≤ k + m*(k+1-i), ∃ K : ℝ, 1 ≤ K ∧ ‖Moment.point c k n‖ ≤ K ∧
        (ε*(1+Real.log K) ≤ proximity c j*‖velocity c n-velocity c k‖ ∨
          ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ ‖dyn c (n+1)‖ ∧
            ε*(1+Real.log K+Real.log (1/θ)) ≤ proximity c j*‖rate c n‖)) :
    Ample c := by
  by_contra f
  obtain ⟨d,v,F⟩ := expanding s f b t e w m (half_pos u)
  obtain ⟨k,i,j,W,J,L,n,z,K,a,h,Y⟩ := H d v
  obtain ⟨P,_,Q,G⟩ := F W J L
  obtain ⟨X,V⟩ := G n z K a h
  have D := (proximity_pos s.exceptional_mem.2 j).le
  have R := Real.log_nonneg a
  have A {x M : ℝ} (o : 0 < M) (q : x ≤ P*M) (g : ε*M ≤ proximity c j*x) : False := by
    have U := g.trans (mul_le_mul_of_nonneg_left q D)
    rw [← mul_assoc] at U
    exact (half_lt_self u).not_ge ((le_of_mul_le_mul_right U o).trans Q)
  rcases Y with Y|⟨θ,p,r,y,Y⟩
  · exact A (by positivity) X Y
  have Z := Real.log_nonneg ((one_le_div p).mpr r)
  exact A (by positivity) (V θ p r y) Y
end WindowLaw

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

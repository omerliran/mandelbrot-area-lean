module

public import MandelbrotArea.CubicRepelAvoid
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
# An isolated expanding point from a close return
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

public theorem anchor (Ω : Source c k r R A B δ) (H : Base c k L)
    (g : L ≤ r) (u : i < j) (v : j ≤ k)
    (w : 32*ν*A ≤ ‖dyn c (i+1)‖) (p : 0 < ν)
    (P : ‖critical i c‖^2 + L^2 ≤ T*L^2)
    (S : Stretch ((quad c)^[j-i]) (critical (i+1) c) (ν*r^2) (1+ε) M)
    (d : dist (critical (j+1) c) (critical (i+1) c) < ν*r^2*ε/4)
    (a : dist (critical (j+1) c) (critical (i+1) c) ≤ ε*(L^2/2)) :
    ∃ z, Isolated c z (j-i) L T (ν/2) ε ∧
      ε*dist z (critical (i+1) c) ≤ dist (critical (j+1) c) (critical (i+1) c) := by
  have E : (quad c)^[j-i] (critical (i+1) c) = critical (j+1) c := by
    rw [critical_split,show i+1+(j-i) = j+1 by omega]
  rw [← E] at d
  obtain ⟨z,Z,F,D,J⟩ := fixed S d
  rw [E] at D
  have B₀ : dist z (critical (i+1) c) ≤ L^2/2 :=
    le_of_mul_le_mul_left (D.trans a) (by linarith only [S.factor])
  have C : dist z (critical (i+1) c) < ν*r^2/4 := by
    apply lt_of_mul_lt_mul_left _ (by linarith only [S.factor] : 0 ≤ ε)
    rw [E] at d
    linarith only [D,d]
  have X : ball z (ν/2*L^2) ⊆ ball (critical (i+1) c) (ν*r^2) := by
    intro y b
    rw [mem_ball]
    linarith only [mem_ball.mp b,C,dist_triangle y z (critical (i+1) c),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.pos.le g 2) p.le,
      mul_pos p (pow_pos Ω.pos 2)]
  refine ⟨z,⟨?_,?_,F,?_,fun y b ↦ J y (X b),fun q m n y b ↦ avoids Ω u v p w m n (X b)⟩,D⟩
  · have W := dist_triangle (critical (i+1) c) z c
    rw [square_distance,dist_comm _ z] at W
    linarith only [B₀,W,sq_nonneg L,pow_le_pow_left₀ H.pos.le (H.earlier i (u.le.trans v)) 2]
  · have W := dist_triangle z (critical (i+1) c) c
    rw [square_distance] at W
    linarith only [W,P,B₀,sq_nonneg L]
  · have A := (S.slope z Z).1
    rwa [(state _ _ _).2.deriv] at A
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

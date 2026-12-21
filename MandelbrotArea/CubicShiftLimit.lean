module

public import MandelbrotArea.CubicShiftComparison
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
# Moving a fixed lag between two nearby starting visits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shift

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

@[expose] public def Near (𝒰 : Ultrafilter ι) (c : ℂ) (K₀ I J : ι → ℕ) (B T η : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (𝒰:Filter ι), Shielded c (K₀ v) B ∧
    Revisit c (K₀ v) (I v) (J v) T η ε

public theorem same_limit (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (p : Near 𝒰 c K₀ I J B T η) (q : Near 𝒰 c K₀ I U₀ B T 0)
    (d : ∀ᶠ v in (𝒰:Filter ι), J v-I v = V₀ v-U₀ v)
    (v : z ∈ ball (0:ℂ) 1) :
    Tendsto (fun i ↦ dist (lagSlope c (K₀ i) (U₀ i) (V₀ i) z) (lagSlope c (K₀ i) (I i) (J i) z))
      (𝒰:Filter ι) (𝓝 0) := by
  obtain ⟨a,A,D⟩ := exists_between (mem_ball_zero_iff.mp v)
  obtain ⟨r,M,P,_,H⟩ := full_family 𝒰 s f b t e p ((_root_.norm_nonneg z).trans_lt A) D
  have R := (all_flat 𝒰 s f b t q).tendsto_at v
  have L := ((R.dist (tendsto_const_nhds (x:=(1:ℂ)))).div_const r).const_mul (16*M/r)
  rw [dist_self,zero_div,mul_zero] at L
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ L
  filter_upwards [R.eventually (ball_mem_nhds _ (half_pos P)),H,p 1 one_pos,d] with i y E m W
  apply comparison s P (m.2.first.le.trans m.2.last) v W _ y
  apply E
  rw [mem_ball,scale_distance s,mul_comm a]
  exact mul_lt_mul_of_pos_left A (proximity_pos s.exceptional_mem.2 _)
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

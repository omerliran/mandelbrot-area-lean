module

public import MandelbrotArea.CubicRepelPrecision
public import MandelbrotArea.CubicRepelSquares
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
# Strong visits near an expanding collision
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

/-- An expanding close pair rules out weak visits in a uniform
neighborhood through the full shielded time. -/
public theorem strong_visits (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) (y : 0 < η) :
    ∃ d θ : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < θ ∧ ∀ {c : ℂ} {k i j l : ℕ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η d →
      (1+ε)*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ →
      l ∈ Moment.visits c k k (Moment.point c k i) d → θ < ‖dyn c (l+1)‖ := by
  obtain ⟨A,f,F⟩ := Surgery.FlightWindow.source b
  obtain ⟨α,a,g,H⟩ := Gap.RigidReturn.Extension.base b
  have w := one_pos.trans_le f
  let ρ := η/(64*A)
  have p : 0 < ρ := by unfold ρ; positivity
  have W : 64*ρ*A ≤ η := by unfold ρ; field_simp; exact le_rfl
  obtain ⟨ν,q,u,S⟩ := derivative_disk p t (half_pos e)
  let C := T^2/α^2+1
  have R : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  obtain ⟨θ,h,X⟩ := exclusion R (half_pos q) (half_pos e)
  obtain ⟨d,r,m,U,V,Y,Z⟩ := precision t q a (half_pos e) h
  refine ⟨d,θ,r,m,h,?_⟩
  intro c k i j l s I J L N
  have Ω := F s I (norm_nonneg _)
  have K := H s.exceptional_mem.2 I
  have D := Ω.pos
  have A₀ := J.bounded
  have B₀ := J.next
  rw [Moment.point,norm_div,div_le_iff₀ D] at A₀ B₀
  have P := expanding (ε:=ε/2) J.first (y.trans_le J.strong)
    (by rwa [show 2*(ε/2) = ε by ring])
  obtain ⟨M,O⟩ := S D (iterate_entire c _)
    (fun _ z ↦ image Ω J.first J.last B₀ (W.trans J.strong) z) P
  have Q : 32*ν*A ≤ ‖dyn c (i+1)‖ := by
    linarith only [W,J.strong,y,mul_le_mul_of_nonneg_right u w.le]
  have G : ‖critical i c‖^2 + (α*‖critical k c‖)^2 ≤ C*(α*‖critical k c‖)^2 := by
    apply le_trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) A₀ 2) _)
    unfold C
    exact le_of_eq (by field_simp)
  have B₁ := squares Ω J.bounded J.next J.gap
  have Y₁ := B₁.trans_lt (mul_lt_mul_of_pos_right U (pow_pos D 2))
  have Y₂ := B₁.trans (mul_le_mul_of_nonneg_right V (sq_nonneg _))
  obtain ⟨z,I₀,C₀⟩ := anchor Ω K (mul_le_of_le_one_left D.le g) J.first J.last Q q G O
    (by linarith only [Y₁]) (by linarith only [Y₂])
  have Y₃ := C₀.trans (B₁.trans (mul_le_mul_of_nonneg_right Y (sq_nonneg _)))
  have E : dist z (critical (i+1) c) ≤ θ*(α*‖critical k c‖)^2/2 := by
    apply le_of_mul_le_mul_left _ (half_pos e)
    linarith only [Y₃]
  have L₀ := J.last
  obtain ⟨l₀,l₁⟩ := mem_visits.mp N
  have G₀ := squares Ω (J.bounded.trans (le_add_of_nonneg_right zero_le_one))
    (post_size N J.bounded m) l₁
  apply X K s (by omega : j-i ≤ k+1) I₀ (by omega : l+1 ≤ k+1)
  linarith only [G₀,E,dist_triangle (critical (l+1) c) (critical (i+1) c) z,
    dist_comm z (critical (i+1) c),mul_le_mul_of_nonneg_right Z (sq_nonneg ‖critical k c‖)]
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic

module

public import MandelbrotArea.RimReturnPlaneExchangeCrossing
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
# Normalization on one fixed window
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
public lemma normalize (m : 1 ≤ M) (h : 2*M ≤ R)
    (v : Budget c 0 F X) (p : 0 ≤ X)
    (a : AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R))
    (q : w ∈ patch c k M) (t : R*X < ‖zoom (critical k c) F w‖) :
    ∃ G y, Budget c 0 G (1/R) ∧
      AnalyticOnNhd ℂ (zoom (critical k c) G) (patch c k R) ∧
      y ∈ patch c k (2*M) ∧ 1 ≤ ‖zoom (critical k c) G y‖ ∧
      ∀ z ∈ patch c k (2*M), ‖zoom (critical k c) G z‖ ≤ 1 := by
  have e := one_pos.trans_le m
  have d := (show 0 < 2*M by positivity).trans_le h
  have Q : w ∈ patch c k (2*M) := larger e (by linarith only [e]) q
  have i : patch c k (2*M) ⊆ patch c k R := larger (by positivity) h
  obtain ⟨y,k₁,Z⟩ := (patch_compact c k (2*M)).exists_isMaxOn ⟨_,Q⟩
    (a.continuousOn.norm.mono i)
  let A := ‖zoom (critical k c) F y‖
  have r : R*X < A := t.trans_le (Z Q)
  have u : 0 < A := lt_of_le_of_lt (by positivity) r
  let x := (1:ℂ)/(A:ℂ)
  have f : ‖x‖ = 1/A := by
    unfold x
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg u.le]
  have j : zoom (critical k c) (fun z ↦ x*F z) = fun z ↦ x*zoom (critical k c) F z := by
    funext z
    rw [zoom,zoom,mul_left_comm]
  have U : ‖x‖*X ≤ 1/R := by
    rw [f,div_mul_eq_mul_div,div_le_div_iff₀ u d]
    linarith only [r]
  refine ⟨_,y,(Flight.Jet.multiply v x).increase U,?_⟩
  rw [j]
  refine ⟨fun z m ↦ analyticAt_const.mul (a z m),k₁,?_,?_⟩
  · rw [norm_mul,f,div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ u).mpr (by rw [one_mul])
  intro z m
  rw [norm_mul,f,div_mul_eq_mul_div,one_mul,div_le_one u]
  exact Z m

public lemma analytic_zoom (p : 1 ≤ R)
    (a : AnalyticOnNhd ℂ H (patch c k (2*R)))
    (q : ∀ z, TestedOn c k (2*R) z → zoom (critical k c) F z = H z) :
    AnalyticOnNhd ℂ (zoom (critical k c) F) (patch c k R) := by
  intro x m
  have s := one_pos.trans_le p
  apply (a x (larger s (by linarith only [s]) m)).congr
  filter_upwards [ball_mem_nhds x (show 0 < 1/(2*R) by positivity)] with y j
  exact (q y (Moment.window_iff.mp (plus p m (mem_ball.mp j).le))).symm

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

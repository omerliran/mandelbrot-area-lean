module

public import MandelbrotArea.RimReturnPlaneFlightCoincide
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
# Comparing time differences by pulling back a common target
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
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
public lemma transport (p : 0 < d) (g : Family G K) (l : m ≤ n)
    (b : Branch c u o d n G) (f : Branch c u o d m H) (q : 0 < η) (h : η ≤ 1/2)
    (a : ∀ z : ℂ, ‖z‖ ≤ 1/2 → dist (H z) (G z) < η/(64*K))
    (t : ‖z‖ ≤ 1/2) :
    dist ((quad c)^[n-m] (u*Target o d z)) (u*Target o d z) ≤ ‖u‖*(d*η) := by
  obtain ⟨w,j,r,U⟩ := meeting g q h t (a z t)
  have V : (quad c)^[n-m] (u*Target o d z) = u*Target o d w := by
    rw [← f z (mem_ball_zero_iff.mpr (by linarith only [t])),← U,← iterate_add_apply,
      Nat.sub_add_cancel l,b w j]
  rw [V,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm,stretch_target _ _ _ p]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r.le p.le) (norm_nonneg _)

public lemma from_target (v : u ≠ 0) (p : 0 < d)
    (m : dist y (u*o) ≤ ‖u‖*d/2) :
    ∃ z, ‖z‖ ≤ 1/2 ∧ u*Target o d z = y := by
  have i := norm_pos_iff.mpr v
  refine ⟨(y/u-o)/(d:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm,Plane.shifted v,
      div_le_iff₀ p,div_le_iff₀ i]
    linarith only [m]
  rw [Target,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel,
    mul_div_cancel₀ _ v]

public lemma flat (v : u ≠ 0) (p : 0 < d) (w : d ≤ ‖o‖) (g : Family G K)
    (l : m ≤ n) (b : Branch c u o d n G) (f : Branch c u o d m H)
    (q : 0 < η) (h : η ≤ 1/2)
    (a : ∀ z : ℂ, ‖z‖ ≤ 1/2 → dist (H z) (G z) < η/(64*K)) :
    WideFlat.DiskAt c (u*o) (n-m) (d/‖o‖*‖u*o‖) η := by
  have r := p.trans_le w
  have Z : d/‖o‖*‖u*o‖ = ‖u‖*d := by rw [norm_mul,mul_comm ‖u‖,← mul_assoc,
    div_mul_cancel₀ _ r.ne',mul_comm]
  rw [Z]
  intro y t
  obtain ⟨z,i,rfl⟩ := from_target v p (by
    linarith only [mem_closedBall.mp t,mul_pos (norm_pos_iff.mpr v) p] :
      dist y (u*o) ≤ ‖u‖*d/2)
  exact (transport p g l b f q h a i).trans_eq (by ring)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

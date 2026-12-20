module

public import MandelbrotArea.RimReturnPlaneLagAffine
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
# Displacement and Taylor estimates under large magnification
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

/-- At every test time and in every fixed power, a point in the
unit disk witnesses the displacement in rescaled coordinates. -/
public theorem obstruct_zoom (t : 1 ≤ T) (g : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k n m q j : ℕ} {L : ℝ},
      Base c k L → InfiniteReturns c → m ≤ n → n ≤ k → 0 < n →
      dist (critical n c) c ≤ T*L^2 → η ≤ ‖dyn c n‖ →
      0 < q → 0 < j → q*j ≤ k+1 →
      ∃ w : ℂ, ‖w‖ ≤ 1 ∧
        δ < dist ((Rotor.zoom c (critical m c) q (‖dyn c m‖*L^2))^[j] w) w := by
  obtain ⟨δ,e,H⟩ := obstruct t g
  refine ⟨δ,e,?_⟩
  intro c k n m q j L B s l b u f v y Y W
  obtain ⟨z,a,R⟩ := H B s l b u f v (Nat.mul_pos y Y) W
  have P := B.pos
  have D := norm_pos_iff.mpr (s.nonzero m)
  have p : 0 < ‖dyn c m‖*L^2 := by positivity
  rw [zoom_dist (x:=critical m c) p,mul_comm δ] at R
  refine ⟨_,?_,lt_of_mul_lt_mul_left R p.le⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p,← dist_eq_norm]
  linarith only [mem_closedBall.mp a,p]

public lemma balanced_error (B : Base c k L) (s : InfiniteReturns c)
    (Y : Balanced c k i m L T κ₁ ε α) (q : ε ≤ 1) :
    let f := Rotor.zoom c (critical m c) (i-m) (‖dyn c m‖*L^2)
    ∀ w : ℂ, 16*ε*‖w‖ < α →
      α*‖f w-(f 0+mulAt c (critical m c) (i-m)*w)‖ ≤ 256*ε*‖w‖^2 := by
  have P := B.pos
  have D := norm_pos_iff.mpr (s.nonzero m)
  have R := (Y.ratio s).1
  have A : (quad c)^[i-m] (critical m c) = critical i c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel Y.stop.le,critical_eq]
  have S : ‖dyn c m‖ ≤ 2*ε := by
    linarith only [Y.lower,Y.low,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c i))]
  exact fun _ ↦ zoom_error Y.inverse A (by linarith only [q,R]) (by positivity)
    (mul_le_mul_of_nonneg_right S (sq_nonneg L)) P

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

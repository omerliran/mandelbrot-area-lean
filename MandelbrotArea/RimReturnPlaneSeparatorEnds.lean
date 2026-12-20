module

public import MandelbrotArea.RimReturnPlaneSeparatorPrice
public import MandelbrotArea.AttractDecay
public import MandelbrotArea.RimReturnGapTubeIsolate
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
# Strong return segments without a collision assumption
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}


/-- Two visits on one protected scale. Neither closeness to each
other nor an order relation between their associated time lengths
is part of the hypothesis. -/
public structure Ends (c : ℂ) (k i m : ℕ) (B T η : ℝ) : Prop where
  time : m+1+i = k
  shield : Shielded c k B
  size : ‖Moment.point c k i‖ ≤ T
  first : η ≤ ‖dyn c (i+1)‖
  last : η ≤ ‖dyn c (k+1)‖

public lemma Ends.lt (w : Ends c k i m B T η) : i < k := by
  have := w.time
  omega

public lemma Ends.earlier (s : InfiniteReturns c) (w : Ends c k i m B T η) :
    Shielded c i (T^2*B) := by
  have a := norm_pos_iff.mpr (s.no_center k)
  have H := w.size
  rw [Moment.point,norm_div,div_le_iff₀ a] at H
  intro j f x o
  apply (pow_le_pow_left₀ (norm_nonneg _) H 2).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (w.shield j (f.trans w.lt.le) x o) (sq_nonneg _)

public lemma Ends.gain (w : Ends c k i m B T η) (Ω : Source c k r R A B δ)
    (h : 1 ≤ B) (t : 1 ≤ T) :
    η ≤ ‖deriv ((quad c)^[m+1]) (critical i c)‖ *
      (A*(256*scaleCost*(T^2*B)^2)) := by
  have J := PhaseTube.shielded_slope Ω.returns.exceptional_mem.2
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) h) (w.earlier Ω.returns)
  have V := Ω.earlier i w.lt.le
  rw [← Ω.final] at V
  have X := w.last
  have E := dyn_add c i (m+1)
  rw [w.time] at E
  rw [Rescaling.critical_step,E,norm_mul] at X
  rw [Rescaling.critical_step] at J
  have Z := zero_le_one.trans Ω.norm
  linarith only [X,mul_le_mul_of_nonneg_left V
    (mul_nonneg (norm_nonneg (deriv ((quad c)^[m+1]) (critical i c)))
      (norm_nonneg (dyn c i))),
    mul_le_mul_of_nonneg_left J (mul_nonneg
      (norm_nonneg (deriv ((quad c)^[m+1]) (critical i c))) Z)]

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

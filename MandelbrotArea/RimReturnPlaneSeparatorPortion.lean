module

public import MandelbrotArea.RimReturnPlaneSeparatorStart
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
# Local conditions on a segment of the critical orbit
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


/-- Local hypotheses for the separation argument. Radius and
derivative floor use one common positive constant. The last
derivative is a derivative of the remaining iterate. -/
public structure Portion (c : ℂ) (k i m : ℕ) (B T η : ℝ) : Prop where
  time : m+1+i = k
  shield : Shielded c k B
  size : ‖critical i c‖ ≤ T*‖critical k c‖
  avoid : ∀ j ≤ m+1, ∀ z, (quad c)^[j] z = 0 →
    η*‖critical k c‖ ≤ dist z (critical i c)
  cap : ∀ z, ‖z‖ < η →
    ‖(quad c)^[m+1] (critical i c+critical k c*z)/critical k c‖ ≤ 2
  gain : η ≤ ‖deriv ((quad c)^[m+1]) (critical i c)‖

/-- Strong ends supply all three local estimates uniformly. -/
public theorem portions (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i m : ℕ}, Ends c k i m B T η → Portion c k i m B T d := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  let r := (1/16)*η/(16*T*A)
  let C := A*(256*scaleCost*(T^2*B)^2)
  have p := one_pos.trans_le a
  have q := one_pos.trans_le t
  have j := one_pos.trans_le Span.scale_one
  have X : 0 < C := by unfold C; positivity
  have Y : 0 < r := by unfold r; positivity
  refine ⟨min r (η/C),lt_min Y (div_pos e X),?_⟩
  intro k i m w
  have V := F s w.shield w.last
  have g := norm_pos_iff.mpr (s.no_center k)
  have h := w.size
  rw [Moment.point,norm_div,div_le_iff₀ g] at h
  refine ⟨w.time,w.shield,h,?_,?_,?_⟩
  · intro j l z o
    exact (le_div_iff₀ g).mp ((min_le_left ..).trans (w.separation V t l o).le)
  · intro z f
    have H := start_disk (κ₀:=fun _ : Unit ↦ k) (I₀:=fun _ ↦ i)
      (ν₀:=fun _ ↦ m) (v:=()) w V t (f.trans_le (min_le_left ..))
    rwa [segment,returns,mark,Moment.point,mul_add,mul_div_cancel₀ _ (s.no_center _)] at H
  exact (min_le_right ..).trans ((div_le_iff₀ X).mpr (w.gain V b t))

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

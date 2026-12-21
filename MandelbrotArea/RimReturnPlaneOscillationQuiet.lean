module

public import MandelbrotArea.RimReturnPlaneOscillationMatch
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
/-!
# Simultaneous cancellation at the original parameter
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}

public lemma product (h : dyn a i ≠ 0) :
    ‖deriv (critical i) a‖ = ‖dyn a i‖*‖partialSum a (i+1)‖ := by
  rw [partialSum,← ratio_up_to h,← norm_mul,mul_div_cancel₀ _ h]

/-- Both signed sums are tiny at the base point. -/
public theorem quiet (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) (z : 0 < η) :
    ∃ d > (0:ℝ), ∀ {k i j : ℕ} {R : ℝ}, Moving c k i j B T L α ε R d →
      R*‖partialSum c (i+1)‖ ≤ η*‖critical k c‖^2 ∧
      R*‖partialSum c (j+1)‖ ≤ η*‖critical k c‖^2 := by
  obtain ⟨γ,μ,_,d,o,_,l,_,q,g,H⟩ := limits s f b t u p v e
  obtain ⟨ξ,d₁,r,h,F⟩ := Turning.slope_bound s f b
    (show 1 ≤ T+1 by linarith only [t]) u (mul_pos z l)
  obtain ⟨ρ,d₂,w,y,G⟩ := Turning.collision s f b t u p v e r
  refine ⟨min d (min d₁ (min ρ d₂)),lt_min q (lt_min h (lt_min w y)),?_⟩
  intro k i j R P
  have D := relax P (min_le_left ..)
  have J := relax P (min_le_right ..)
  have W := relax J (min_le_right ..)
  have S := G P.shield (relax W (min_le_right ..)).small P.first P.last P.bound
    P.pos P.center P.cost P.motion (relax W (min_le_left ..)).gap
  have K := norm_pos_iff.mpr (s.no_center k)
  have L₀ (n) (I : n ≤ j) (Y : ‖critical n c‖ ≤ (T+1)*‖critical k c‖)
      (Z : μ ≤ ‖critical k c‖*‖dyn c n‖) :
      R*‖partialSum c (n+1)‖ ≤ η*‖critical k c‖^2 := by
    have A := F P.shield (relax J (min_le_left ..)).small S (I.trans P.last) Y
      P.pos P.center (budget P I)
    rw [product (s.nonzero n)] at A
    apply le_of_mul_le_mul_left _ l
    linarith only [mul_le_mul_of_nonneg_left A K.le,mul_le_mul_of_nonneg_right Z
      (mul_nonneg P.pos.le (norm_nonneg (partialSum c (n+1))))]
  obtain ⟨M,N,_,_⟩ := H D
  refine ⟨L₀ _ P.first.le (left D g) M,L₀ _ le_rfl
    (P.bound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) K.le)) ?_⟩
  exact M.trans (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right o.le)).trans N) K.le)
end Oscillation
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

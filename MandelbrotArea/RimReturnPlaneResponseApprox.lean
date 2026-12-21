module

public import MandelbrotArea.RimReturnPlaneResponseTame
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
# Uniform control from bounded linear responses with small weighted mean error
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
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

/-- A bounded approximate solution of the linear recurrence makes
the actual relative parameter motion arbitrarily small throughout
the specified disk. The mean tolerance is chosen before M or n. -/
public theorem approximation (s : InfiniteReturns c) (b : 1 ≤ B)
    (u : 1 ≤ L) (e : 0 < ε) :
    ∃ η > (0:ℝ), ∀ M : ℝ, 1 ≤ M → ∃ d > (0:ℝ),
      ∀ {k n : ℕ} {Y : ℕ → ℂ}, Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      (∀ i ≤ n, ‖Y i‖ ≤ M) → defect c Y n ≤ η*weights c n →
      ∀ a : ℂ, weights c n*dist a c ≤ L*‖critical k c‖^2 →
      ∀ i ≤ n, ‖critical i a-critical i c‖ ≤ ε*‖critical i c‖ := by
  obtain ⟨θ,v,F⟩ := track b (half_pos e)
  have z := one_pos.trans_le u
  have o := one_pos.trans_le b
  have g := one_pos.trans_le Span.scale_one
  let η := θ/(12*L)
  have h : 0 < η := by unfold η;positivity
  have l : η*(12*L) = θ := div_mul_cancel₀ _ (by positivity)
  refine ⟨η,h,?_⟩
  intro M m
  have y := one_pos.trans_le m
  obtain ⟨d,p,H⟩ := corrections s b u h v m
  refine ⟨min d (ε/(2*L*M*B*scaleCost)),by positivity,?_⟩
  intro k n Y U W J D Q a A i I
  let X := θ*‖critical k c‖^2
  have x : 0 ≤ X := by unfold X; positivity
  have t := (le_mul_of_one_le_left dist_nonneg (weights_one c n)).trans A
  obtain ⟨R,K⟩ := lt_min_iff.mp W
  have T := trial_small h.le (show 0 ≤ dist a c from dist_nonneg) x D
    (fun _ j ↦ H U R (j.le.trans J) t)
  have V : dist a c*trial c Y (dist a c) X n ≤ X := by
    unfold X at *
    linarith only [mul_le_mul_of_nonneg_left T (show 0 ≤ dist a c from dist_nonneg),
      mul_le_mul_of_nonneg_left Q (show 0 ≤ dist a c from dist_nonneg),
      mul_le_mul_of_nonneg_left A h.le,show η*(12*L)*‖critical k c‖^2 = θ*‖critical k c‖^2 by rw [l]]
  have G := F s U J ((trial_bound le_rfl x V).trans V) i I
  have N : ‖(a-c)*Y i‖ ≤ ε/2*‖critical i c‖ := by
    rw [norm_mul,← dist_eq_norm]
    apply (mul_le_mul t (D i I) (norm_nonneg _) (by positivity)).trans
    have O := (lt_div_iff₀ (by positivity)).mp K
    have Z := mul_le_mul_of_nonneg_left (Pivot.floor s b U (I.trans J))
      (show 0 ≤ L*‖critical k c‖*M by positivity)
    linarith only [Z,mul_le_mul_of_nonneg_right O.le (norm_nonneg (critical i c))]
  linarith only [G,N,norm_sub_norm_le (critical i a-critical i c) ((a-c)*Y i)]
end Response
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

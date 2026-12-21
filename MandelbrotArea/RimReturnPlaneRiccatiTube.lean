module

public import MandelbrotArea.RimReturnPlaneRiccatiStable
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
# Uniform approximation over a disk of initial conditions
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

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Tangent
open Coupling Concentration

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

public theorem shifted_cost (h : Stable X₅ G₅ K θ n)
    (p : ‖z‖ ≤ θ) (l : θ ≤ 1) :
    velocityCost (translate X₅ z) G₅ n ≤ (2+2*K)*θ := by
  have r := (norm_nonneg _).trans p
  have d : 0 ≤ energy G₅ n := by unfold energy;positivity
  have H := h.length
  rw [volume_eq] at H
  have e := (le_add_of_nonneg_left (by unfold variation;positivity)).trans H
  have J := mul_le_mul (show ‖z‖^2 ≤ θ by
    linarith only [p,mul_le_mul_of_nonneg_left (p.trans l) (norm_nonneg z)]) e d r
  apply (translate_cost _ _ _ _).trans
  linarith only [h.square,J]

public theorem tube (k : 1 ≤ K) (e : 0 < ε) :
    ∃ θ > (0:ℝ), θ ≤ 1 ∧ ∀ {X G Z : ℕ → ℂ} {n : ℕ} {z : ℂ},
      Flow (translate X z) G Z → Stable X G K θ n → ‖z‖ ≤ θ →
      ∀ i ≤ n, ‖Z i-X i‖ ≤ ε := by
  have o := one_pos.trans_le k
  obtain ⟨ρ,t,H⟩ := uniform (show 1 ≤ K+1 by linarith only [o]) (half_pos e)
  let θ := min (min (ε/2) 1) (min (ρ/(2+2*K)) (ρ^2/(1+4*K^2+K)))
  have l : θ ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have a : θ ≤ ε/2 := (min_le_left ..).trans (min_le_left ..)
  have f : (2+2*K)*θ ≤ ρ :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right ..).trans (min_le_left ..))
  have g : (1+4*K^2+K)*θ ≤ ρ^2 :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨θ,by unfold θ;positivity,l,?_⟩
  intro X G Z n z F D v i I
  have L : K ≤ K+1 := by linarith
  have B : Bounds (translate X z) G (K+1) ρ n :=
    ⟨fun j J ↦ (norm_add_le _ _).trans (add_le_add (D.size j J) (v.trans l)),
      fun j J ↦ (D.phase j J).trans L,
      fun j J ↦ (force_le D v l J).trans (g.trans
        (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [o])))⟩
  have V := D.length.trans L
  rw [volume_eq,← translate_volume _ _ z] at V
  have T := H F B V ((shifted_cost D v l).trans f) i I
  rw [show Z i-X i = Z i-translate X z i+z by unfold translate;ring]
  exact (norm_add_le _ _).trans ((add_le_add T (v.trans a)).trans_eq (add_halves _))
end Riccati
end Signed
end Tangent
end Allowance
end Intervals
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

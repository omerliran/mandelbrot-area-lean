module

public import MandelbrotArea.RimReturnPlaneLinearResponseAbsolute
public import MandelbrotArea.RimReturnPlaneLinearResponseZero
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
# Exact period and two simultaneous score bounds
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

public theorem component_of_tube (h : Tube c n R L)
    (E : ∀ a : ℂ, dist a c ≤ R → ‖dyn a n‖ ≤ 32*‖dyn c n‖) :
    ∃ H : ↑components, period H = n+1 ∧ dist c (central H).val ≤ R/2 ∧
      Periods.score c H ≤ (192*‖dyn c (n+1)‖)^2 ∧
      Periods.score c H ≤ (3*‖critical n c‖^2/L)^2 := by
  obtain ⟨a,d,z⟩ := locate h
  have u : dist a c ≤ R := d.trans (half_le_self h.rad.le)
  obtain ⟨H,w,e,j⟩ := Return.component z (h.first a u)
  refine ⟨H,w,by rw [e,dist_comm];exact d,?_⟩
  have A := (mul_le_mul_of_nonneg_left d (norm_nonneg (deriv (critical n) a))).trans
    (param_bound h d z)
  rw [Periods.score,j,e,dist_comm,centerDerivative,norm_mul,norm_mul,Complex.norm_two]
  constructor
  · apply pow_le_pow_left₀ (by positivity) _ 2
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
    have K := mul_le_mul (E a u) A (by positivity) (by positivity)
    linarith only [K]
  · apply pow_le_pow_left₀ (by positivity) _ 2
    rw [le_div_iff₀ h.thickness]
    have p := h.thickness
    have K := mul_le_mul (phase_bound h u) A (by positivity) (by positivity)
    linarith only [K]

/-- A large terminal response produces a component of exactly the desired
period. The derivative score bound does not require the terminal
visit to be in a bounded band. -/
public theorem component (b : 1 ≤ B) :
    ∃ δ > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k →
      0 < R → R*‖velocity c n‖ = 4 → 24*R*before c n ≤ 1 →
      R^2*moment c n ≤ δ*‖critical k c‖^2 →
      ∃ H : ↑components, period H = n+1 ∧ dist c (central H).val ≤ R/2 ∧
        Periods.score c H ≤ (192*‖dyn c (n+1)‖)^2 ∧
        Periods.score c H ≤ (3*‖critical n c‖^2/(δ*‖critical k c‖^2))^2 := by
  obtain ⟨θ,t,H⟩ := tube b
  obtain ⟨η,e,E⟩ := variation b
  refine ⟨min θ η,lt_min t e,?_⟩
  intro c k n R s U I p W J O
  have G := H s U I p W J (O.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)))
  have Q : Tube c n R (min θ η*‖critical k c‖^2) := by
    have x := norm_pos_iff.mpr (s.no_center k)
    refine ⟨p,by positivity,G.end_value,G.tangent,G.first,?_⟩
    exact fun a y d l ↦ G.approx a y d (l.trans (mul_le_mul_of_nonneg_right
      (min_le_left ..) (sq_nonneg _)))
  exact component_of_tube Q (fun _ d ↦ E s U I d J
    (O.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))))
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

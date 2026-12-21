module

public import MandelbrotArea.RimReturnPlaneSuffixNecessary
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
# The same encounter for a bounded normalized center distance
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

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}
variable {Z₁ X₁ : ℕ → ℂ} {U₀ : ℕ → ℝ}
open Intervals Intervals.Allowance Intervals.Allowance.Tangent
open Intervals.Allowance.Tangent.Signed
variable {D₅ E₅ F₅ R₅ : ℝ}

public theorem obstruction (s : InfiniteReturns c) (f : ¬Ample c) (t₀ : 0 < T) :
    ∀ᶠ n in atTop, ∀ {k : ℕ} {t L ε : ℝ}, Extension.Base c k t → n ≤ k →
      0 < L → 0 < ε → ε ≤ 1/8 → ‖dyn c (n+1)‖ ≤ T →
      (4 ≤ L*‖velocity c n‖ ∨ 8*proximity c n < L) →
      40*ε*(L*weights c n)*‖dyn c n‖ ≤ ‖critical n c‖ →
      ∃ i, Contact c n i t (65536*L/ε) := by
  filter_upwards [not_frequently.mp (mt (pair_coverage s t₀) f)] with n H
  intro k t L ε V U p e v q g r
  apply contacts s V U (by positivity)
  intro j l h w
  apply H
  rw [show 65536*L/ε*weights c j = 65536*(L*weights c j)/ε by ring] at h
  rw [show 65536*L/ε/4*weights c n = 16384*(L*weights c n)/ε by ring] at w
  exact ⟨j,L,ε,⟨l,p,e,v,h,Or.inr w,r⟩,Or.inl q,g⟩

/-- An upper bound on the normalized center distance suffices.
The derivative of the terminal visit need not be bounded below. -/
public theorem distance (s : InfiniteReturns c) (f : ¬Ample c)
    (t₀ : 0 < T) (m : 1 ≤ M) :
    ∀ᶠ n in atTop, ∀ {k : ℕ} {t : ℝ}, Extension.Base c k t → n ≤ k →
      ‖dyn c (n+1)‖ ≤ T → proximity c n*weights c n*‖dyn c n‖ ≤ M*‖critical n c‖ →
      ∃ i, Contact c n i t (212336640*M*proximity c n) := by
  filter_upwards [obstruction s f t₀] with n H
  intro k t V U q g
  have d := proximity_pos s.exceptional_mem.2 n
  have o := one_pos.trans_le m
  have E : 1/(360*M) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [m]
  have J : 40*(1/(360*M))*(9*proximity c n*weights c n)*‖dyn c n‖ ≤ ‖critical n c‖ := by
    field_simp
    linarith only [g]
  have R := H V U (show 0 < 9*proximity c n by positivity) (by positivity) E q
    (Or.inr (by linarith only [d])) J
  rwa [show 65536*(9*proximity c n)/(1/(360*M))=212336640*M*proximity c n by field_simp;ring] at R
end Suffix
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

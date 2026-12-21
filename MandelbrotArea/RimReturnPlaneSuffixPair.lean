module

public import MandelbrotArea.RimReturnPlaneSuffixMethods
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
# An initial disk and a terminal gap with one cut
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

/-- Information about two elementary blocks meeting at j. The
first one uses a source disk, the second a gap at its target. -/
public structure Pair (c : ℂ) (j n : ℕ) (L ε : ℝ) : Prop where
  order : j ≤ n
  pos : 0 < L
  tol : 0 < ε
  cap : ε ≤ 1/8
  input : InjOn ((quad c)^[j]) (ball c (65536*(L*weights c j)/ε))
  output : (∀ i < n-j, 65536*(L*weights c n)/ε*‖dyn c n‖ ≤ dist (critical i c) (critical n c)) ∨
    Wide c n j (16384*(L*weights c n)/ε)
  size : 40*ε*(L*weights c n)*‖dyn c n‖ ≤ ‖critical n c‖

public lemma leading (V : Pair c j n L ε) :
    Block c 0 j L (ε*(L*weights c j)) (2*(L*weights c j)) ε := by
  have t := V.tol
  have w := mul_pos V.pos (weights_pos c j)
  have p := V.pos
  have z : ‖partialSum c (0+1)‖ ≤ weights c 0 := partialSum_le le_rfl
  refine by_source (Nat.zero_le _) (by positivity) t (by linarith only [V.cap]) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left z p.le,mul_le_mul_of_nonneg_right V.cap w.le,w]
  rw [Nat.sub_zero,show critical 0 c = c from rfl,show dyn c 0 = 1 from rfl,norm_one,mul_one,
    show 32768*(2*(L*weights c j))/ε = 65536*(L*weights c j)/ε by ring]
  exact V.input

public lemma following (s : InfiniteReturns c) (V : Pair c j n L ε) :
    Block c j n L (ε*(L*weights c j)+ε*(2*(L*weights c j))) (2*(L*weights c n)) ε := by
  have t := V.tol
  have p := V.pos
  have w := mul_pos p (weights_pos c j)
  have a := mul_pos p (weights_pos c n)
  have z : ‖partialSum c (j+1)‖ ≤ weights c j := partialSum_le le_rfl
  refine ⟨V.order,by positivity,t,by linarith only [V.cap],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left z p.le,mul_le_mul_of_nonneg_right V.cap w.le,w,
      mul_le_mul_of_nonneg_left (weights_mono c V.order) p.le]
  rw [show 4096*(2*(2*(L*weights c n)))/ε=16384*(L*weights c n)/ε by ring]
  rcases V.output with Z|Z
  · apply from_gap s (by positivity)
    rw [show 4*(16384*(L*weights c n)/ε)=65536*(L*weights c n)/ε by ring]
    exact Z
  exact Z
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

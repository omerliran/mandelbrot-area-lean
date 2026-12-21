module

public import MandelbrotArea.RimReturnPlaneSuffixPair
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
# Coverage criteria with no sum of parameter velocities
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

public theorem pair_component (s : InfiniteReturns c) (V : Pair c j n L ε)
    (g : 4 ≤ L*‖velocity c n‖ ∨ 8*proximity c n < L) :
    ∃ H : ↑components, period H = n+1 ∧ dist c (central H).val ≤ L/2 ∧
      Periods.score c H ≤ (24*‖dyn c (n+1)‖)^2 ∧
      Periods.score c H ≤ (3*‖critical n c‖^2/(ε*(L*weights c j)))^2 := by
  have p := V.pos
  have e := V.tol
  have w := weights_pos c j
  have q := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weights_mono c V.order) (mul_pos e p).le)
    (norm_nonneg (dyn c n))
  obtain ⟨H,J,A,B,D⟩ := component s (by positivity : 0 < ε*(L*weights c j)) p.le
    ((Blocks.start.next (leading V)).next (following s V)) (by linarith only [V.size,q]) g
  refine ⟨H,J,A,B.trans ?_,D⟩
  have h : 1*(1+8*ε)*(1+8*ε) ≤ 4 := by
    have a : 1+8*ε ≤ 2 := by linarith only [V.cap]
    rw [one_mul]
    exact (mul_self_le_mul_self (by positivity) a).trans_eq (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith only [h]) (norm_nonneg _)) 2

public theorem pair_coverage (s : InfiniteReturns c) (t : 0 < T)
    (h : ∃ᶠ n in atTop, ∃ j L ε, Pair c j n L ε ∧
      (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖^2 ≤ T*(ε*(L*weights c j))) ∧
      (4 ≤ L*‖velocity c n‖ ∨ 8*proximity c n < L)) : Ample c := by
  apply VariableDisk.repeated (show 0 < (24*T)^2 by positivity)
  refine h.mono ?_
  rintro n ⟨j,L,ε,V,w,g⟩
  obtain ⟨H,J,_,a,b⟩ := pair_component s V g
  refine ⟨H,J,?_⟩
  rcases w with u|u
  · exact a.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left u (by norm_num)) 2)
  have p := mul_pos V.tol (mul_pos V.pos (weights_pos c j))
  apply b.trans
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [div_le_iff₀ p]
  linarith only [u,mul_pos t p]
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

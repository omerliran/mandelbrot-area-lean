module

public import MandelbrotArea.RimReturnPlaneSeparatorPrefix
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
# Exponential and interval tests for coverage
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

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale

/-- The critical radius at shielded times cannot become
exponentially small if coverage fails. -/
public theorem subexponential (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 < L) (A : ℝ) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → A < L^k*‖critical k c‖ := by
  obtain ⟨j,p⟩ := pow_unbounded_of_one_lt (4:ℝ) t
  obtain ⟨T,θ,u,v,F⟩ := early_strong s f b j
  filter_upwards [F,short_scale s b t A p u v] with k G H h
  obtain ⟨m,l,q,o⟩ := G h
  have w : 2*j*m ≤ k := by
    have R := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n:=j)).le)
    rw [pow_succ',mul_add,mul_one] at l
    have : 0 < 2^j := by positivity
    omega
  refine lt_of_not_ge (H h k m w ?_)
  rw [Rescaling.critical_step] at o
  linarith only [o,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c m))]

public theorem rate_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 < L)
    (h : ∃ᶠ k in atTop, Shielded c k B ∧ L^k*‖critical k c‖ ≤ A) : Ample c := by
  by_contra f
  obtain ⟨_,⟨g,j⟩,y⟩ := (h.and_eventually (subexponential s f b t A)).exists
  exact j.not_gt (y g)

public theorem interval_coverage (s : InfiniteReturns c) (b : 1 ≤ B)
    (d : 0 < δ) (t : 1 < L)
    (h : ∃ᶠ k in atTop, Shielded c k B ∧ ∃ n : ℕ,
      L^(k-n)*‖critical k c‖ ≤ A ∧ (1+δ)*proximity c k ≤ proximity c n) :
    Ample c := by
  by_contra f
  obtain ⟨_,⟨g,n,j,o⟩,y⟩ := (h.and_eventually (logarithmic s f b d t A)).exists
  exact o.not_gt (y g n j)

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

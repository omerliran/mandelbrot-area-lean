module

public import MandelbrotArea.RimReturnPlaneClearThrough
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

/-!
# Coverage from an early fold, a preimage, or a center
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

/-- Either a fold on a fixed phase disk, a point mapping to zero
there, or a nearby center in reciprocal mass units is sufficient.
The tested orbit can be shorter by any prescribed fixed factor. -/
public theorem coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (L : ℝ) (N : ℕ)
    (H : ∀ A η d : ℝ, 1 ≤ A → 0 < η → 0 < d →
      ∃ k h n : ℕ, Shielded c k B ∧ ‖critical k c‖ < d ∧
        Absent c k h A η ∧ n ≤ N*(h+1) ∧
        (¬InjOn ((quad c)^[n]) (ball c (T*‖critical k c‖^2)) ∨
          (∃ x ∈ zeros c n, dist x c ≤ T*‖critical k c‖^2) ∨
          weights c n*proximity c n ≤ L*‖critical k c‖^2)) : Ample c := by
  by_contra f
  obtain ⟨A,η,d,u,p,q,F⟩ := through s f b t N
  obtain ⟨K,θ,w,v,r,o,G⟩ := far s f b L N
  obtain ⟨k,h,n,U,Y,Z,m,Q⟩ := H (max A K) (min η θ) (min d w)
    (u.trans (le_max_left ..)) (lt_min p r) (lt_min q o)
  have V := norm_nonneg (critical k c)
  have J : Absent c k h A η := fun j l D ↦
    (mul_le_mul_of_nonneg_right (le_max_left ..) V).trans_lt
      (Z _ l ((min_le_left ..).trans D))
  have W : Absent c k h K θ := fun j l D ↦
    (mul_le_mul_of_nonneg_right (le_max_right ..) V).trans_lt
      (Z _ l ((min_le_right ..).trans D))
  obtain ⟨I,E⟩ := F U (Y.trans_le (min_le_left ..)) J n m
  rcases Q with X|⟨x,X,D⟩|D
  · exact X I
  · exact D.not_gt (E x X)
  exact D.not_gt (G U (Y.trans_le (min_le_right ..)) W m)

/-- No collision, relative expansion or lower bound on a partial
sum. The mass is taken only through n. -/
public theorem early (s : InfiniteReturns c) (b : 1 ≤ B) (L : ℝ)
    (H : ∀ C d : ℝ, 1 ≤ C → 0 < d → ∃ k n : ℕ, Shielded c k B ∧
      ‖critical k c‖ < d ∧ (∀ m < n, C*‖critical k c‖ < ‖critical m c‖) ∧
        weights c n*proximity c n ≤ L*‖critical k c‖^2) : Ample c := by
  apply coverage s b le_rfl L 1
  intro A η d t _ q
  obtain ⟨k,n,U,Y,Z,V⟩ := H A d t q
  exact ⟨k,n,n,U,Y,fun i l _ ↦ Z i l,by omega,Or.inr (Or.inr V)⟩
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

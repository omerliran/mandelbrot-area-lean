module

public import MandelbrotArea.RimReturnPlaneSeparatorBlockBudget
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
# Clearance with a pass count chosen after measuring the errors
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
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

namespace GuardedLag
variable {σ₁ : ι → ℂ}

/-- A single constant works for all pass counts, even when the
count is chosen from the errors after seeing the parameter. -/
public theorem growing (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ v in l,
      ∀ a ∈ closedBall c (α*proximity c (κ₀ v)), ∀ {N : ℕ} {d : ℝ}, 0 < N →
        dist (σ₁ v*(critical (J₁ v) a / critical (I₀ v) a)) 1 ≤ d →
        (N:ℝ)^2*d ≤ γ →
        ‖deriv ((quad a)^[J₁ v-I₀ v]) (critical (I₀ v) a)‖ ≤ 1 + 1/(4*(N:ℝ)) →
        (∀ m : ℕ, 0 < m → m ≤ N →
          dist (σ₁ v*(critical (I₀ v+m*(J₁ v-I₀ v)) a / critical (I₀ v) a)) 1 ≤
            2*(m:ℝ)*d) ∧
        ∀ n ≤ I₀ v+(N+1)*(J₁ v-I₀ v), critical n a ≠ 0 := by
  obtain ⟨K,b,W⟩ := w.block s p q
  obtain ⟨R,M,r,y,H⟩ := w.family s p q
  obtain ⟨γ,u,F⟩ := budget r y b
  refine ⟨γ,u,?_⟩
  filter_upwards [W,H,w.step] with v Y V S a L N d t G J E
  have A := Y _ L
  have Z := A.1 _ le_rfl
  have B₀ := dist_nonneg.trans G
  obtain ⟨P,U,X⟩ := F t B₀ J
  have D := signed_passes S.2 S.1 Z r y (V _ L) t G E P U
  refine ⟨D,?_⟩
  intro n l₀
  rcases le_total n (I₀ v) with z|z
  · exact A.1 _ z
  apply exclude_blocks S.2 Z b A.2 _ n z l₀
  intro m m₀ m₁
  have l₁ : 2*(m:ℝ)*d ≤ 2*(N:ℝ)*d :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast m₁) (by norm_num)) B₀
  exact (D _ m₀ m₁).trans_lt (l₁.trans_lt X)

end GuardedLag

end WeakReturn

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

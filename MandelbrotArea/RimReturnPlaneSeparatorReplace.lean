module

public import MandelbrotArea.RimReturnPlaneSeparatorLocalDisk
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
# Replacing a fast zero without changing its depth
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

/-- A zero of any derivative size in the inner ball can be
replaced by a zero of the same iterate in the larger ball, with
one derivative bound for the entire family. -/
public theorem replace_limit (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (p : 0 < d) (q : 0 < ε)
    (h : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (t : ∀ᶠ i in (L:Filter ι), ν₀ i+1 ≤ κ₀ i)
    (w : ∀ᶠ i in (L:Filter ι), LocalMap c (κ₀ i) (ν₀ i) (W₁ i) d K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (L:Filter ι),
      (∃ z, (quad c)^[ν₀ i+1] z = 0 ∧ dist z (W₁ i) < ε*‖critical (κ₀ i) c‖) →
      ∃ x, (quad c)^[ν₀ i+1] x = 0 ∧ dist x (W₁ i) < 4*ε*‖critical (κ₀ i) c‖ ∧
        ‖mulAt c x (ν₀ i+1)‖ ≤ C := by
  obtain ⟨m,F,H,G⟩ := regular L s p w
  let Z := basePoint c κ₀ W₁
  let Y := segment c κ₀ ν₀ Z
  let U := sheet (L:Filter ι) Y
  by_cases r : ∃ z ∈ frontier U, ‖z‖ < 3*ε
  · obtain ⟨z,f,u⟩ := r
    obtain ⟨C,a,J⟩ := boundary_zeros L s b h t H G f q
    refine ⟨C,a,?_⟩
    filter_upwards [J] with i A _
    obtain ⟨y,o,l,v⟩ := A
    exact physical s _ _ _ i o (by
      linarith only [norm_sub_norm_le y z,dist_eq_norm y z,u,l]) v
  have D : closedBall (0:ℂ) (2*ε) ⊆ regularSet (L:Filter ι) Y :=
    (closedBall_subset_ball (by linarith only [q] : 2*ε < 3*ε)).trans
      ((inside_ball sheet_open m r (by positivity)).trans sheet_sub)
  obtain ⟨A,J⟩ := BoundedOn.compact (isCompact_closedBall _ _) D
  let M := max 1 A
  have a : 0 < M := lt_max_of_lt_left one_pos
  refine ⟨101376*Real.pi*M/ε,by positivity,?_⟩
  filter_upwards [J] with i V
  rintro ⟨z,o,l⟩
  obtain ⟨y,u,v,_⟩ := landing s κ₀ ν₀ W₁ i o l
  refine ⟨z,o,l.trans_le (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),?_⟩
  rw [← v] at o ⊢
  apply price s κ₀ ν₀ Z i q a _ le_rfl o
  intro x j
  have X : x ∈ closedBall (0:ℂ) (2*ε) := by
    rw [mem_closedBall]
    linarith only [mem_ball.mp j,dist_triangle x y 0,dist_zero_right y,u]
  exact (V x X).trans (le_max_right ..)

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

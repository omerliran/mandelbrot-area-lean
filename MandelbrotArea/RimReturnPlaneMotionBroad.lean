module

public import MandelbrotArea.RimReturnPlaneMotionDeepZero
public import MandelbrotArea.RimReturnPlaneMotionSideBound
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
# Uniform control over every compact parameter disk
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
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- The lag maps are a bounded analytic family in a phase disk
about one above every compact parameter subdisk. -/
public theorem full_family (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < α) (q : α < 1) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ v in (L:Filter ι),
      ∀ a ∈ ball c (α*proximity c (κ₀ v)), ∀ z ∈ ball (1:ℂ) r,
        ‖relativeMap a (I₀ v) (J₁ v) z‖ ≤ M := by
  obtain ⟨β₁,x,y⟩ := exists_between q
  obtain ⟨m,m₀,G⟩ := deep_zeros L s f b₀ t e w p q (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨d,K,d₀,k,F⟩ := precritical_distance b₀ t e (m+1)
  let H := 2*α/(β₁-α)
  have A := one_pos.trans_le (Punctures.cost_one k H)
  have B₁ := one_pos.trans_le (Punctures.cost_one (by norm_num : (1:ℝ) ≤ 4) 2)
  refine ⟨1/Punctures.cost H K/2,Punctures.cost 2 4*4,by positivity,by positivity,?_⟩
  filter_upwards [G,w _ d₀,clear_extra L s f b₀ t e w (p.trans x) y (m+1),
    disk_flat L s f b₀ t e w one_pos q] with v V g J O a o z Z
  obtain ⟨Y,U⟩ := V
  obtain ⟨X,W⟩ := U _ (ball_subset_closedBall o)
  have S := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have C := slice_core s (κ₀ v) x
  have E := g.2.last
  have D := g.2.first
  have N := J _ (C.inside (ball_subset_closedBall o)) (I₀ v) (by omega)
  apply bound_from_zero D N (Punctures.cost_one k H)
    (Nat.mul_pos m₀ (Nat.sub_pos_of_lt D)) X W (O _ o) _ (ball_subset_closedBall Z)
  intro n n₀ l b Y₁
  apply moved_separation J (mul_pos p S).le C (ball_subset_closedBall o) k
    (F s g.1 g.2 le_rfl) n₀ _ Y₁
  rw [Nat.add_mul,one_mul]
  omega

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

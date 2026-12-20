module

public import MandelbrotArea.RimReturnPlaneSeparatorInside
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
# Boundedness beyond every path avoiding finitely controlled zeros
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

open Rescaling.Growth

/-- The obstacles are exact preimages with derivative bounded by
the cap C, in the normalized phase coordinates. -/
@[expose] public def corridor (F : ℂ → ℂ) (T C d : ℝ) :=
  {z : ℂ | ‖z‖ ≤ T ∧ ∀ w, F w = 0 → ‖deriv F w‖ ≤ C → 4*d ≤ dist z w}

public lemma barrier
    (h : ∀ y ∈ closedBall (0:ℂ) (T+3*d) ∩ frontier U,
      ∃ w, F w = 0 ∧ dist w y < d ∧ ‖deriv F w‖ ≤ C) :
    ∀ z ∈ corridor F T C d, ‖z‖ ≤ T ∧ ∀ y ∈ frontier U, 3*d ≤ dist z y := by
  intro z i
  refine ⟨i.1,?_⟩
  intro y k
  by_contra! l
  have R := i.1
  rw [← dist_zero_right] at R
  obtain ⟨w,a,b,e⟩ := h y ⟨mem_closedBall.mpr
    (by linarith only [R,dist_triangle y z 0,l,dist_comm z y]),k⟩
  linarith only [dist_triangle_right z w y,i.2 w a e,l,b]

/-- If the limit map on the initial component is nonconstant, then
one derivative cap controls every accessible endpoint, with uniform
bounds throughout a full disk about the endpoint. -/
public theorem path_bound (L : Ultrafilter ι) (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B)
    (t : ∀ᶠ i in (L:Filter ι), ν₀ i+1 ≤ κ₀ i)
    (p : SheetMap f (sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁)))
    (v : ∀ z ∈ sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁),
      Regular (L:Filter ι) (segment c κ₀ ν₀ Z₁) f z ∧
      Regular (L:Filter ι) (deriv ∘ segment c κ₀ ν₀ Z₁) (deriv f) z)
    (m : (0:ℂ) ∈ sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁))
    (T : ℝ) (a : 0 < d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ i in (L:Filter ι),
      ∀ x : ℂ, x ≠ 0 → Rescaling.Growth.Crossing (corridor (segment c κ₀ ν₀ Z₁ i) T C d) d 0 x →
        ∀ z ∈ ball x d, ‖segment c κ₀ ν₀ Z₁ i z‖ ≤ K := by
  let U := sheet (L:Filter ι) (segment c κ₀ ν₀ Z₁)
  obtain ⟨C,q,Y⟩ := compact_zeros L s b h t p v (T+3*d) a
  obtain ⟨K,W⟩ := BoundedOn.compact (inside_compact U T d)
    ((inside_sub p.op a).trans sheet_sub)
  refine ⟨C,max K 1,q,lt_max_of_lt_right one_pos,?_⟩
  filter_upwards [Y,W] with i H G x n g z l
  exact (G z (crossing_inside p.op m a (barrier H) g n l)).trans (le_max_left ..)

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

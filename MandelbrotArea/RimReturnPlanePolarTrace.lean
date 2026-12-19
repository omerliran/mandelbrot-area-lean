module

public import MandelbrotArea.RimReturnPlanePolarMaximum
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
# Regularity inside circles with bounded local multiplicity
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
namespace Polar
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

public theorem Trace.interior (a : Trace l c κ₀ Y)
    (p : 0 < r) (t : 1 ≤ T)
    (n : ∀ᶠ i in l, (visits c (κ₀ i) (κ₀ i) x r).card ≤ N)
    (j : ∀ᶠ i in l, sphere x r ⊆ patch c (κ₀ i) T)
    (u : ∀ᶠ i in l, ∀ z ∈ sphere x r, ‖Y i z‖ ≤ 1) :
    ball x r ∩ Reach.clear l c κ₀ ⊆ regularSet l Y := by
  rintro z ⟨v,m⟩
  unfold Reach.clear at m
  obtain ⟨M,d,w,q,A⟩ := Punctured.eventually_inside m
  have o := one_pos.trans_le t
  have f := one_pos.trans_le w
  refine ⟨ball z d ∩ ball x r,inter_mem (ball_mem_nhds _ q) (isOpen_ball.mem_nhds v),
    ((1+2*r*M)^2)^(N+1),?_⟩
  filter_upwards [a (max T M) (t.trans (le_max_left _ _)),n,j,u,A]
    with i h e b g l w₀ m₀
  obtain ⟨H,D,E⟩ := h
  have U := l m₀.1
  rw [E (larger f (le_max_right T M) U)]
  refine maximum p f o D e b ?_ m₀.2 U
  intro y j
  rw [← E (larger o (le_max_left T M) (b j))]
  exact g y j

/-- The extra consequence of having only finitely many poles locally. -/
public structure Protected (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (S W : Set ℂ) : Prop
    extends Wall l c κ₀ S W where
  disks : ∀ x : ℂ, ∀ r : ℝ, ∀ N : ℕ, 0 < r → sphere x r ⊆ S →
    (∀ᶠ i in l, (visits c (κ₀ i) (κ₀ i) x r).card ≤ N) →
    ball x r ∩ Reach.clear l c κ₀ ⊆ W

public theorem protect (a : Trace l c κ₀ Y) (t : 1 ≤ T)
    (h : Wall l c κ₀ S (regularSet l Y))
    (j : ∀ᶠ i in l, S ⊆ patch c (κ₀ i) T)
    (u : ∀ᶠ i in l, ∀ z ∈ S, ‖Y i z‖ ≤ 1) :
    Protected l c κ₀ S (regularSet l Y) := by
  refine ⟨h,?_⟩
  intro x r N p e n
  exact a.interior p t n (j.mono fun _ v ↦ e.trans v)
    (u.mono fun _ w _ m ↦ w _ (e m))

end Polar

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

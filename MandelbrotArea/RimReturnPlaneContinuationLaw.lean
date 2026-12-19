module

public import MandelbrotArea.RimReturnPlaneSurvivorDichotomy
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
# Propagation of orbit clearance on inverse branches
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


/-- Clearance up to the last step of an orbit segment in the scale of a return. -/
@[expose] public def Avoid (c u z : ℂ) (n : ℕ) (a : ℝ) : Prop :=
  ∀ j < n, a*‖u‖ ≤ ‖(quad c)^[j] z‖

/-- All sufficiently small returning paths lift over one fixed disk size.
The first index where the estimate holds may depend on the clearance. -/
@[expose] public def places (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) : Set ℂ :=
  {o ∈ Reach.clear l c κ₀ | ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, 0 < a → ∀ᶠ i in l,
    let u := critical (κ₀ i) c
    ∀ z : ℂ, ∀ n : ℕ, 0 < n →
      z ∈ closedBall (u*o) (‖u‖*d) →
      (quad c)^[n] z ∈ closedBall (u*o) (‖u‖*d) →
      Avoid c u z n a → ∃ g, Lift c g ((quad c)^[n] z) n (‖u‖*d) ∧ g ((quad c)^[n] z) = z}

/-- Exception set for liftability inside the clear domain. -/
@[expose] public def failures (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :=
  Reach.clear l c κ₀ \ places l c κ₀

/-- Isolated failures and even totally disconnected sets of failures are allowed. -/
@[expose] public def Lifts (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) :=
  IsTotallyDisconnected (failures l c κ₀)

/-- A family of inverse branches tending to the identity after rescaling.
The orbit above the disk center avoids a fixed central hole. -/
@[expose] public def IdentityAt (l : Filter ι) (c : ℂ) (κ₀ τ₁ : ι → ℕ) (o : ℂ) : Prop :=
  ∃ d a : ℝ, 0 < d ∧ 0 < a ∧ ∃ G : ι → ℂ → ℂ,
    (∀ᶠ i in l, let u := critical (κ₀ i) c
                Lift c (G i) (u*o) (τ₁ i) (‖u‖*d) ∧
                Avoid c u (G i (u*o)) (τ₁ i) a) ∧
    ∀ z ∈ ball o d, Tendsto (fun i ↦ G i (critical (κ₀ i) c*z)/critical (κ₀ i) c) l (𝓝 z)

public lemma dilate (u w z : ℂ) : dist (u*z) (u*w) = ‖u‖*dist z w := by
  rw [dist_eq_norm,← mul_sub,norm_mul,dist_eq_norm]

public lemma expand (p : u ≠ 0) (h : z ∈ ball w d) : u*z ∈ ball (u*w) (‖u‖*d) := by
  rw [mem_ball,dilate]
  exact mul_lt_mul_of_pos_left (mem_ball.mp h) (norm_pos_iff.mpr p)

public lemma recenter (g₁ : Lift c g w n d) (p : 0 < r) (q : r + dist z w ≤ d) :
    Lift c g z n r :=
  ⟨g₁.pos,p,g₁.ana.mono (ball_subset_ball' q),fun y m ↦ g₁.inv y (ball_subset_ball' q m)⟩

public lemma near (g₁ : Lift c g w n d) (p : 16*dist z w < d) :
    ‖g w‖/2 ≤ ‖g z‖ ∧ ‖g z‖ ≤ 2*‖g w‖ := by
  have e := g₁.motion (z:=z) (by linarith [dist_nonneg (x:=z) (y:=w)])
  have h : dist (g z) (g w) ≤ ‖g w‖/2 := by
    apply le_of_mul_le_mul_left _ g₁.radius
    linarith only [e,mul_le_mul_of_nonneg_right p.le (norm_nonneg (g w))]
  constructor <;> linarith [abs_le.mp (abs_norm_sub_norm_le (g z) (g w)),dist_eq_norm (g z) (g w)]

public lemma avoid_near (g₁ : Lift c g w n d) (h : Avoid c u (g w) n A)
    (p : 16*dist z w < d) : Avoid c u (g z) n (A/2) := by
  intro j t
  have e := (near (g₁.suffix t) p).1
  simp only [comp_apply] at e
  linarith only [e,h j t]

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

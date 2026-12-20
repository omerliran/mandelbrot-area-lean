module

public import MandelbrotArea.RimReturnPlaneOrderedFirst
public import MandelbrotArea.RimReturnPlaneContinuationLaw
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
# Shortening a path that has no inverse of the target radius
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
/-- An inverse of a sufficiently expanding suffix sends the test disk
into a disk of half its radius around the preceding visit. -/
public lemma contraction (p : 0 < R) (v : Lift c g y n (250*R))
    (m : 4 ≤ ‖deriv ((quad c)^[n]) (g y)‖) :
    MapsTo g (ball y R) (ball (g y) (R/2)) := by
  have f := v.chain (mem_ball_self v.radius)
  have t : 4*‖deriv g y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right m (norm_nonneg _)).trans_eq f
  intro z w
  have i := mem_ball.mp w
  have a := (physical_growth v.ana v.inj (by linarith : 8*dist z y < 250*R)).1
  rw [mem_ball]
  linarith only [a,i,mul_le_mul_of_nonneg_left t (dist_nonneg (x:=z) (y:=y))]

public lemma compose (p : 0 < R) (v : Lift c g y n (250*R))
    (m : 4 ≤ ‖deriv ((quad c)^[n]) (g y)‖)
    (t : Lift c f (g y) i (R/2)) :
    Lift c (f ∘ g) y (n+i) R := by
  have M := contraction p v m
  have h : ball y R ⊆ ball y (250*R) := ball_subset_ball (by linarith)
  refine ⟨Nat.add_pos_left v.pos _,p,fun z w ↦
    (t.ana _ (M w)).comp (v.ana _ (h w)),?_⟩
  intro z w
  rw [comp_apply,iterate_add_apply,t.inv _ (M w),v.inv _ (h w)]

@[expose] public def blocked (c z y : ℂ) (n : ℕ) (R : ℝ) :=
  ¬∃ G, Lift c G y n R ∧ G y = z

public lemma shorten (p : 0 < R) (h : blocked c z y n R)
    (a : i < n) (v : Lift c g y (n-i) (250*R))
    (m : 4 ≤ ‖deriv ((quad c)^[n-i]) ((quad c)^[i] z)‖) (u : g y = (quad c)^[i] z) :
    blocked c z ((quad c)^[i] z) i (R/2) := by
  rintro ⟨f,d,t⟩
  rw [← u] at m d t
  have E := compose p v m d
  rw [Nat.sub_add_cancel a.le] at E
  exact h ⟨_,E,t⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

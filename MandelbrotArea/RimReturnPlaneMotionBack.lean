module

public import MandelbrotArea.RimReturnPlaneMotionBranch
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
# Backward orbits under a uniformly expanding local return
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
/-- Pull one nearby target back inside the same small disk. -/
public theorem Stretch.back (H : Stretch f x r L M)
    (p : 0 < ρ) (v : 16*ρ ≤ r) (q : dist y x ≤ ρ)
    (a : dist (f x) x ≤ ρ) (b₀ : ρ + dist (f x) x ≤ L*ρ) :
    ∃ z, f z = y ∧ dist z x ≤ ρ ∧ L*dist z x ≤ dist y x + dist (f x) x ∧
      HasDerivAt f (deriv f z) z ∧ L ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ M := by
  have U := H.slope x (mem_ball_self H.radius)
  have J : y ∈ ball (f x) (r*‖deriv f x‖/4) := by
    apply mem_ball.mpr
    have G : 1 ≤ ‖deriv f x‖ := H.factor.le.trans U.1
    linarith only [dist_triangle_right y (f x) x,p,v,q,a,
      mul_le_mul_of_nonneg_left G H.radius.le]
  obtain ⟨z,m,j⟩ := koebe_quarter' H.regular H.injective J
  have Y := H.growth z m x (mem_ball_self H.radius)
  rw [j] at Y
  have W := Y.trans (dist_triangle_right y (f x) x)
  exact ⟨z,j,le_of_mul_le_mul_left (W.trans ((add_le_add_left q _).trans b₀))
    (zero_lt_one.trans H.factor),W,(H.regular z m).differentiableAt.hasDerivAt,H.slope z m⟩

/-- The displacement error is absorbed once. Every further inverse
step then improves the excess above the error floor. -/
public theorem Stretch.pull (H : Stretch f x r L M)
    (p : 0 < ρ) (v : 16*ρ ≤ r) (q : dist y x ≤ ρ) (e : 0 < θ)
    (a : dist (f x) x ≤ ρ) (b₀ : ρ + dist (f x) x ≤ L*ρ)
    (u : θ + dist (f x) x ≤ L*θ) (m : ℕ) :
    ∃ z, f^[m] z = y ∧ dist z x ≤ ρ ∧ dist z x ≤ θ + ρ/L^m ∧
      HasDerivAt (f^[m]) (deriv (f^[m]) z) z ∧
      L^m ≤ ‖deriv (f^[m]) z‖ ∧ ‖deriv (f^[m]) z‖ ≤ M^m := by
  have l := zero_lt_one.trans H.factor
  induction m with
  | zero =>
    refine ⟨y,rfl,q,by rw [pow_zero,div_one];linarith only [e,q],?_⟩
    simp only [iterate_zero,deriv_id',norm_one,pow_zero,le_refl,and_true]
    exact hasDerivAt_id _
  | succ m ih =>
    obtain ⟨w,g,d,j,h,s,t⟩ := ih
    obtain ⟨z,i,b,c₀,Z,A,B⟩ := H.back p v d a b₀
    have X := (show HasDerivAt (f^[m]) (deriv (f^[m]) w) (f z) by rwa [i]).comp z Z
    refine ⟨z,by rw [iterate_succ_apply,i,g],b,?_,?_⟩
    · rw [pow_succ,← div_div]
      apply le_of_mul_le_mul_left _ l
      rw [mul_add,mul_div_cancel₀ _ l.ne']
      linarith only [c₀,u,j]
    rw [iterate_succ,X.deriv,norm_mul,pow_succ,pow_succ]
    exact ⟨X,mul_le_mul s A l.le (norm_nonneg _),
      mul_le_mul t B (norm_nonneg _) ((norm_nonneg _).trans t)⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

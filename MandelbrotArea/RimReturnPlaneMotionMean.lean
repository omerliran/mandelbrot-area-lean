module

public import MandelbrotArea.RimReturnPlaneMotionCross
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
# A large derivative over an annulus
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
/-- A holomorphic map which travels from the inner disk to the
outside of a given annulus must have a large derivative somewhere
over the annulus. -/
public theorem cross_large (h : AnalyticOnNhd ℂ f univ) (p : ‖f 0‖ ≤ r)
    (q : r < R) (v : R ≤ ‖f z‖) (t : 0 < T) (e : T*‖z‖ < R-r) :
    ∃ y : ℂ, ‖y‖ ≤ ‖z‖ ∧ ‖f y‖ ∈ Icc r R ∧ T < ‖deriv f y‖ := by
  let k (u : ℝ) := (u:ℂ)*z
  have a (u : ℝ) : HasDerivAt k z u := by
    have m := (Complex.ofRealCLM.hasDerivAt (x:=u)).mul_const z
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using m
  have b (u : ℝ) : HasDerivAt (f ∘ k) (z • deriv f (k u)) u :=
    (h (k u) (mem_univ _)).differentiableAt.hasDerivAt.scomp u (a u)
  have D : Differentiable ℝ (f ∘ k) := fun u ↦ (b u).differentiableAt
  obtain ⟨u,U,w,W,E,F,H⟩ := cross_interval D.continuous.norm
    (by simpa [k] using p) q (by simpa [k] using v)
  by_contra! N
  have G (x : ℝ) (J : x ∈ Icc u w) : ‖deriv (f ∘ k) x‖ ≤ ‖z‖*T := by
    have Y : ‖k x‖ ≤ ‖z‖ := by
      unfold k
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (U.1.trans J.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) (J.2.trans W.2)
    rw [(b x).deriv,norm_smul]
    exact mul_le_mul_of_nonneg_left (N _ Y (H x J)) (norm_nonneg _)
  have Z := (convex_Icc u w).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ D x) G (left_mem_Icc.mpr W.1) (right_mem_Icc.mpr W.1)
  have V : ‖w-u‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr W.1)]
    linarith only [W.2,U.1]
  have B := Z.trans (mul_le_of_le_one_right (by positivity) V)
  have M := norm_sub_norm_le ((f ∘ k) w) ((f ∘ k) u)
  change ‖(f ∘ k) u‖ = r at E
  change ‖(f ∘ k) w‖ = R at F
  linarith only [E,F,M,B,e]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

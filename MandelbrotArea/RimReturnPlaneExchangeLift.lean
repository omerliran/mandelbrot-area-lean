module

public import MandelbrotArea.RimReturnPlaneExchangeLocal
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
# Bounds on all suffixes of a landing branch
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
public structure Lift (c : ℂ) (g : ℂ → ℂ) (w : ℂ) (n : ℕ) (d : ℝ) : Prop where
  pos : 0 < n
  radius : 0 < d
  ana : AnalyticOnNhd ℂ g (ball w d)
  inv : ∀ y ∈ ball w d, (quad c)^[n] (g y) = y

namespace Lift
variable (h₁ : Lift c g w n d)
include h₁

public lemma inj : InjOn g (ball w d) :=
  LeftInvOn.injOn (f₁':=(quad c)^[n]) h₁.inv

public lemma base : (quad c)^[n] (g w) = w := h₁.inv _ (mem_ball_self h₁.radius)

public lemma suffix (t : j < n) : Lift c ((quad c)^[j] ∘ g) w (n-j) d := by
  refine ⟨by omega,h₁.radius,fun y u ↦ ((iterate_entire c j) _ (mem_univ _)).comp
    (h₁.ana y u),?_⟩
  intro y u
  rw [Function.comp_apply,← iterate_add_apply,Nat.sub_add_cancel t.le,h₁.inv _ u]

public lemma chain (m : y ∈ ball w d) :
    ‖deriv ((quad c)^[n]) (g y)‖*‖deriv g y‖ = 1 := by
  have e : id =ᶠ[𝓝 y] (quad c)^[n] ∘ g := by
    filter_upwards [isOpen_ball.mem_nhds m] with z v
    exact (h₁.inv _ v).symm
  have h := (((iterate_entire c n _ (mem_univ _)).differentiableAt.hasDerivAt.comp y
    (h₁.ana _ m).differentiableAt.hasDerivAt).congr_of_eventuallyEq e).unique (hasDerivAt_id y)
  rw [← norm_mul,h,norm_one]

public lemma avoids : (0:ℂ) ∉ g '' ball w d := by
  rintro ⟨z,u,p⟩
  have j := h₁.chain u
  have y : deriv ((quad c)^[n]) 0 = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.pos.ne'
    rw [iterate_succ,deriv_comp 0 ((iterate_entire c _ _ (mem_univ _)).differentiableAt)
      (quad_deriv c 0).differentiableAt,(quad_deriv c 0).deriv,mul_zero,mul_zero]
  rw [p,y,norm_zero,zero_mul] at j
  exact zero_ne_one j

public lemma slope : d*‖deriv g w‖ ≤ 4*‖g w‖ := by
  have d₀ : d*‖deriv g w‖/4 ≤ dist (0:ℂ) (g w) :=
    le_of_not_gt fun i ↦ h₁.avoids (koebe_quarter' h₁.ana h₁.inj (mem_ball.mpr i))
  rw [dist_zero_left] at d₀
  linarith only [d₀]

public lemma motion (h : 8*dist z w < d) :
    d*dist (g z) (g w) ≤ 8*dist z w*‖g w‖ := by
  linarith only [mul_le_mul_of_nonneg_left (physical_growth h₁.ana h₁.inj h).1 h₁.radius.le,
    mul_le_mul_of_nonneg_left h₁.slope (dist_nonneg (x:=z) (y:=w))]

end Lift

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

module

public import MandelbrotArea.RimReturnPlaneDuoDomain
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
# Quantitative obstruction to a contracting univalent return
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- Relative radius t can be arbitrarily small. The coefficient tends to one. -/
public theorem small_disk (p : 0 < R) (q : 0 < t) (b : t < 1)
    (a : AnalyticOnNhd ℂ f (ball x R)) (u : InjOn f (ball x R))
    (m : z ∈ ball x (t*R)) :
    dist (f z) (f x) ≤ ‖deriv f x‖*(t*R)/(1-t)^2 := by
  let g := fun w : ℂ ↦ x+R*w
  have e : (R:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have h : MapsTo g (ball 0 1) (ball x R) := by
    intro w i
    rw [mem_ball,dist_eq_norm,show g w = _ from rfl,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp i)
  have v : AnalyticOnNhd ℂ (f ∘ g) (ball 0 1) :=
    fun y i ↦ (a _ (h i)).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have i : InjOn (f ∘ g) (ball 0 1) :=
    u.comp (fun _ _ _ _ e' ↦ mul_left_cancel₀ e (add_left_cancel e')) h
  let w := (z-x)/(R:ℂ)
  have W : ‖w‖ < t := by
    rw [show w = _ from rfl,norm_div,← dist_eq_norm,Complex.norm_real,
      Real.norm_of_nonneg p.le,div_lt_iff₀ p]
    exact mem_ball.mp m
  have d : HasDerivAt g (R:ℂ) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add x
  have H := Univalent.growth v i (W.trans b)
  have X : g 0 = x := by simp [g]
  have Y : g w = z := by simp [g,w,mul_div_cancel₀ _ e]
  rw [((a _ (h (mem_ball_self one_pos))).differentiableAt.hasDerivAt.comp 0 d).deriv,
    Function.comp_apply,Function.comp_apply,X,Y,← dist_eq_norm,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg p.le] at H
  apply H.trans
  have h₀ : 0 < 1-t := sub_pos.mpr b
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · rw [mul_comm t R,← mul_assoc]
    exact mul_le_mul_of_nonneg_left W.le (by positivity)
  exact pow_le_pow_left₀ (by linarith only [b]) (by linarith only [W]) 2

public theorem univalent_return (s : c ∉ attracting) (p : 0 < R) (q : 0 < t)
    (b : t < 1) (u : InjOn ((quad c)^[n]) (ball x R)) :
    t*R ≤ dist ((quad c)^[n] x) x + ‖deriv ((quad c)^[n]) x‖*(t*R)/(1-t)^2 := by
  by_contra! H
  obtain ⟨r,l,e⟩ := exists_between H
  apply s (mem_iUnion.mpr ⟨n,disk_attracts (z:=x) (lt_of_le_of_lt (by positivity) l) e ?_⟩)
  intro z m
  exact mem_closedBall.mpr ((dist_triangle_right _ _ _).trans
    ((add_le_add (small_disk p q b ((iterate_entire c n).mono (subset_univ _)) u m)
      (dist_comm _ _).le).trans (by rw [add_comm]; exact l.le)))

public theorem derivative_floor (s : c ∉ attracting) (p : 0 < R) (q : 0 < t)
    (b : t < 1) (u : InjOn ((quad c)^[n]) (ball x R))
    (e : dist ((quad c)^[n] x) x ≤ t^2*R) :
    (1-t)^3 ≤ ‖deriv ((quad c)^[n]) x‖ := by
  have a := univalent_return s p q b u
  have y : 0 < 1-t := sub_pos.mpr b
  have h : (1-t)*(t*R) ≤ ‖deriv ((quad c)^[n]) x‖*(t*R)/(1-t)^2 := by
    linarith only [e,a]
  rw [le_div_iff₀ (by positivity : 0 < (1-t)^2)] at h
  apply le_of_mul_le_mul_right _ (mul_pos q p)
  linarith only [h]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

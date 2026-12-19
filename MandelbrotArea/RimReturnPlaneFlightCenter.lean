module

public import MandelbrotArea.RimReturnPlaneFlightLand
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
# Recentring all inverse branches on the same normalized target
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
@[expose] public def unit (o : ℂ) (d : ℝ) (z : ℂ) := (z-o)/(d:ℂ)

public lemma unit_norm (o z : ℂ) (p : 0 < d) :
    ‖unit o d z‖ = dist z o/d := by
  rw [unit,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,dist_eq_norm]

public lemma target_unit (o z : ℂ) (p : 0 < d) :
    Target o d (unit o d z) = z := by
  rw [Target,unit,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]

public lemma chart_derivative (v : u ≠ 0) (p : 0 < d) (f : AnalyticAt ℂ g (u*y)) :
    ‖deriv (fun z ↦ g (u*Target o d z)/u) (unit o d y)‖ = d*‖deriv g (u*y)‖ := by
  let z := unit o d y
  have q : HasDerivAt (fun z ↦ u*Target o d z) (u*((d:ℂ)*1)) z :=
    (((hasDerivAt_id' z).const_mul (d:ℂ)).const_add o).const_mul u
  have a : AnalyticAt ℂ g (u*Target o d z) := by rwa [show z = unit o d y from rfl,target_unit _ _ p]
  change ‖deriv (fun x ↦ (g ∘ fun z ↦ u*Target o d z) x / u) z‖ = _
  rw [((a.differentiableAt.hasDerivAt.comp z q).div_const u).deriv]
  change ‖deriv g (u*Target o d z)*(u*((d:ℂ)*1))/u‖ = _
  rw [mul_one,show z = unit o d y from rfl,target_unit _ _ p,norm_div,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  field_simp

public lemma center (v : u ≠ 0) (p : 0 < d) (h : dist y o ≤ d/128)
    (l : Lift c g (u*y) n (‖u‖*(2*d))) (m : g (u*y) = u*x)
    (a : ‖deriv ((quad c)^[n]) (u*x)‖ < 10^20) :
    ∃ G, AnalyticOnNhd ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
      Branch c u o d n G ∧ (0:ℂ) ∉ G '' ball 0 1 ∧
      G (unit o d y) = x ∧ d ≤ 10^20*‖deriv G (unit o d y)‖ := by
  have D := local_chart (o:=o) (w:=u*y) v p
    (by rw [mul_div_cancel_left₀ _ v];linarith only [h,p])
  let G := fun z ↦ g (u*Target o d z)/u
  have H : Branch c u o d n G := by
    intro z t
    unfold G
    rw [mul_div_cancel₀ _ v,l.inv _ (D t)]
  refine ⟨G,?_,?_,H,?_,?_,?_⟩
  · intro z t
    have i : AnalyticAt ℂ (fun y ↦ u*Target o d y) z :=
      analyticAt_const.mul (target_analytic o d z (mem_univ _))
    exact ((l.ana _ (D t)).comp (f:=fun y ↦ u*Target o d y) i).div analyticAt_const v
  · intro z t w t' j
    have R := H _ t
    rw [j,H _ t'] at R
    exact target_inj o p (mul_left_cancel₀ v R.symm)
  · rintro ⟨z,t,y₀⟩
    exact l.avoids ⟨_,D t,(div_eq_zero_iff.mp y₀).resolve_right v⟩
  · unfold G
    rw [target_unit _ _ p,m,mul_div_cancel_left₀ _ v]
  have T := mem_ball_self (x:=u*y) l.radius
  have J := l.chain T
  rw [m] at J
  unfold G
  rw [chart_derivative v p (l.ana _ T)]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a.le (norm_nonneg (deriv g (u*y)))) p.le,
    congrArg (fun x ↦ d*x) J]

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

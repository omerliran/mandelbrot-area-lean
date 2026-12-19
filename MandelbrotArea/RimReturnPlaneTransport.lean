module

public import MandelbrotArea.RimReturnPlaneBackward
public import MandelbrotArea.RimReturnChartZeros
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
# Extending a balance law to the forward map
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
/-- The forward map is determined by the inverse chart on the full
two-sheeted lift. -/
@[expose] public def Matches (f G : ℂ → ℂ) (v : ℂ) (D : Set ℂ) : Prop :=
  ∀ y ∈ D, ∀ z : ℂ, z^2 = G y → f z = v*y

public lemma match_slope (S₀ : Span G v D univ) (d : v ≠ 0)
    (m : Matches f G v D) (k : y ∈ D) (e : z^2 = G y) (g : AnalyticAt ℂ f z) :
    deriv G y * deriv f z = 2*z*v := by
  have r := m _ k _ e
  have b : f z/v = y := by rw [r,mul_div_cancel_left₀ _ d]
  have j := (S₀.analytic _ k).differentiableAt.hasDerivAt
  have a : HasDerivAt G (deriv G y) (f z/v) := b.symm ▸ j
  have h := a.comp z (g.differentiableAt.hasDerivAt.div_const v)
  have w := (hasDerivAt_id' z).pow 2
  have c : z ∈ region G D := ⟨y,k,e.symm⟩
  have o := S₀.opened Subset.rfl S₀.source
  have t := h.unique (w.congr_of_eventuallyEq (by
    filter_upwards [o.mem_nhds c] with x l
    obtain ⟨u,p,q⟩ := l
    change G (f x/v) = x^2
    rw [m u p x q.symm,mul_div_cancel_left₀ _ d]
    exact q))
  change deriv G y * (deriv f z/v) = _ at t
  rw [← mul_div_assoc,div_eq_iff d] at t
  simpa using t

public theorem transport (S₀ : Span G v D univ) (d : v ≠ 0)
    (m : Matches f G v D) (k : region G D ⊆ W) (u : IsPreconnected W)
    (g : AnalyticOnNhd ℂ f W) (h : AnalyticOnNhd ℂ H univ) (n : H ≠ 0)
    (o : IsOpen V₀) (j : V₀.Nonempty) (s : V₀ ⊆ D) (r : Direct G H v V₀) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ z ∈ W, (deriv f z)^2*H (f z) = A*H z := by
  obtain ⟨A,t,F⟩ := S₀.balance isPreconnected_univ h (fun y ↦ n (funext
    fun z ↦ y (mem_univ z))) o j s r
  have l : AnalyticOnNhd ℂ (fun z ↦ (deriv f z)^2*H (f z)) W :=
    fun z q ↦ ((g.deriv _ q).pow 2).mul ((h _ (mem_univ _)).comp (g z q))
  have v₀ : AnalyticOnNhd ℂ (fun z ↦ A*H z) W :=
    fun z _ ↦ analyticAt_const.mul (h _ (mem_univ z))
  obtain ⟨p,q,e⟩ := S₀.critical
  have z₀ : 0 ∈ region G D := ⟨p,q,by simpa using e⟩
  refine ⟨A,t,?_⟩
  have z := S₀.opened Subset.rfl S₀.source
  suffices EqOn (fun z ↦ (deriv f z)^2*H (f z)) (fun z ↦ A*H z) W from
    fun _ x ↦ this x
  refine l.eqOn_of_preconnected_of_eventuallyEq v₀ u (k z₀) ?_
  filter_upwards [z.mem_nhds z₀] with x a
  have b := g x (k a)
  obtain ⟨y,i,w⟩ := a
  change G y = x^2 at w
  have L := match_slope S₀ d m i w.symm b
  rw [m y i x w.symm]
  apply mul_left_cancel₀ (pow_ne_zero 2 (S₀.deriv_ne i))
  rw [← mul_assoc,← mul_pow,L,show (2*x*v)^2 = 4*G y*v^2 by rw [w];ring,
    F _ i _ w.symm]
  ring

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

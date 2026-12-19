module

public import MandelbrotArea.RimReturnPlanePunctureFinite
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
# A local quadratic bound on the derivative of a holomorphic vector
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Branch
open scoped ComplexConjugate
variable {σ₀ : Type} [Fintype σ₀] {D₁ : σ₀ → ℂ → ℂ} {y₁ : Fin 6 → ℂ}
private lemma real_strict_max (a : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z)
    (h : ∀ᶠ z in 𝓝[≠] x, (f z).re < (f x).re) : False := by
  let g := fun z ↦ Complex.exp (f z)
  have e : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z :=
    a.mono fun z q ↦ q.cexp
  have w : ∀ᶠ z in 𝓝[≠] x, ‖g z‖ < ‖g x‖ := by
    simpa only [g,Complex.norm_exp,Real.exp_lt_exp] using h
  have H : IsLocalMax (norm ∘ g) x := by
    filter_upwards [eventually_nhdsWithin_iff.mp w] with z t
    by_cases i : z = x
    · subst z; exact le_rfl
    exact (t i).le
  obtain ⟨z,i,j⟩ := (w.and ((Complex.norm_eventually_eq_of_isLocalMax e H).filter_mono
    nhdsWithin_le_nhds)).exists
  exact i.ne j

private lemma square_re (x z : ℂ) :
    ‖z-x‖^2 = ‖z‖^2+‖x‖^2-2*(conj x*z).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The holomorphic mixed term cannot have a strict maximum at the centre. -/
public lemma slope_bound (a : ∀ i, AnalyticAt ℂ (D₁ i) x)
    (h : ∀ᶠ z in 𝓝 x, ∑ i, ‖D₁ i z‖^2 ≤ (∑ i, ‖D₁ i x‖^2)+C*‖z-x‖^2) (j : σ₀) :
    ‖deriv (D₁ j) x‖^2 ≤ C := by
  by_contra! u
  let F := fun z ↦ ∑ i, conj (D₁ i x) * D₁ i z
  have e : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ F z := by
    filter_upwards [eventually_all.mpr (fun i ↦ (a i).eventually_analyticAt)]
      with z v
    exact DifferentiableAt.fun_sum fun i _ ↦ (v i).differentiableAt.const_mul _
  have q (y : ℂ) : (∑ i, ‖D₁ i y - D₁ i x‖^2) =
      (∑ i, ‖D₁ i y‖^2)+(∑ i, ‖D₁ i x‖^2)-2*(F y).re := by
    simp only [square_re,F,Complex.re_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.mul_sum]
  have P : (∑ i, ‖D₁ i x‖^2) = (F x).re := by
    have Q := q x
    simp only [sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero] at Q
    linarith only [Q]
  apply real_strict_max e
  have A := ((a j).differentiableAt.hasDerivAt.tendsto_slope.norm.pow 2).eventually
    (lt_mem_nhds u)
  filter_upwards [A,h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z p k j₀
  change C < ‖_root_.slope (D₁ j) x z‖^2 at p
  rw [slope_def_field,norm_div,div_pow,
    lt_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ x from j₀))) 2)] at p
  have L : ‖D₁ j z - D₁ j x‖^2 ≤ ∑ i, ‖D₁ i z - D₁ i x‖^2 :=
    Finset.single_le_sum (f:=fun i ↦ ‖D₁ i z - D₁ i x‖^2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  linarith only [k,q z,p,L,P]

private lemma local_root (a : AnalyticAt ℂ f x) (u : f x ≠ 0) :
    ∃ g, AnalyticAt ℂ g x ∧ (∀ᶠ z in 𝓝 x, f z = g z ^ 2) := by
  obtain ⟨r,h,k⟩ := Metric.mem_nhds_iff.mp
    (a.eventually_analyticAt.and (a.continuousAt.eventually_ne u))
  obtain ⟨g,d,_,q⟩ := AnalyticOnNhd.exists_root (f:=f) (c:=x) (r:=r)
    (fun _ m ↦ (k m).1) (fun _ m ↦ (k m).2) (by decide : (2:ℕ) ≠ 0)
  exact ⟨g,d x (mem_ball_self h),Eventually.mono (ball_mem_nhds x h) q⟩

public lemma tangent (a : ∀ i, AnalyticAt ℂ (D₁ i) x) (u : ∀ i, D₁ i x ≠ 0)
    (h : ∀ᶠ z in 𝓝 x, ∑ i, ‖D₁ i z‖ ≤ (∑ i, ‖D₁ i x‖)+C*‖z-x‖^2) (j : σ₀) :
    ‖deriv (D₁ j) x‖^2 ≤ 4*C*‖D₁ j x‖ := by
  choose E w q using fun i ↦ local_root (a i) (u i)
  have L : ∀ᶠ z in 𝓝 x, (∑ i, ‖D₁ i z‖) = ∑ i, ‖E i z‖^2 := by
    filter_upwards [eventually_all.mpr q] with z d
    exact Finset.sum_congr rfl fun i _ ↦ by rw [d i,norm_pow]
  have P := slope_bound (C:=C) w (by
    filter_upwards [h,L] with z k e
    rwa [← e,← L.self_of_nhds]) j
  have A : deriv (D₁ j) x = 2*E j x * deriv (E j) x := by
    have d := (((w j).differentiableAt.hasDerivAt.pow 2).congr_of_eventuallyEq (q j)).deriv
    simpa using d
  rw [A,norm_mul,norm_mul,mul_pow,mul_pow,(q j).self_of_nhds,norm_pow]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left P (sq_nonneg ‖E j x‖)]

end Branch

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery

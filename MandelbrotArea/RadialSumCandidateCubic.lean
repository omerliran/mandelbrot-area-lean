module

public import MandelbrotArea.RadialSumCorrected
public import MandelbrotArea.RadialSumLogPostRevert
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Differential equations for the first nonlinear correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Cubic

open Three Reversion

@[expose] public def base (l : Label) := 3*l.val+2
@[expose] public def partner (u : ℂ) := u^2+10

/-- The inverse multiplier of the cubic layer is a linear combination
of the inverse of the depressed cubic and a second observable. -/
public theorem branch (l : Label) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = base l ∧
    (∀ᶠ z in 𝓝 0, f z ^3 + 15*f z = 11-621*z/184) ∧
    (∀ᶠ z in 𝓝 0, l.branch.g z = (1/9)*f z + ((-1/9)*partner (f z) + (-2/3))) := by
  obtain ⟨g,h⟩ := LogMean.Post.exists_inverse (kernel_a l.x l.y) (kernel_u l.x l.y)
  have g0 : Tendsto g (𝓝 0) (𝓝 0) := by simpa [h.zero] using h.analytic.continuousAt.tendsto
  let f := fun z ↦ 3*(l.val+g z/l.s)+2
  refine ⟨f,?_,by simp [f,h.zero,base],?_,?_⟩
  · have t := h.analytic
    unfold f
    fun_prop
  · filter_upwards [h.right] with z hz
    have p : mult (l.val + g z/l.s) = z := (l.mult_normal _).trans hz
    unfold f
    unfold mult param at p
    linear_combination -621/184 * p
  · filter_upwards [h.right,g0.eventually l.branch_germ] with z hz u
    have e : l.branch.g z = param (l.val + g z/l.s) := by
      change l.branch.g (g z * kernel l.x l.y (g z)) = _ at u
      rw [hz,← l.param_normal] at u
      exact u
    rw [e]
    unfold f param partner
    ring

@[expose] public def theta (f : ℂ → ℂ) (z : ℂ) := z * deriv f z

@[expose] public def Equation (b : ℂ) (f : ℂ → ℂ) :=
  (fun z ↦ (184:ℂ)^2 * deriv (deriv f) z) =ᶠ[𝓝 0] fun z ↦
    (11*184)*(2*theta (deriv f) z + deriv f z) + (b*f z + (-621)*theta (theta f) z)

public theorem derivatives (h : AnalyticAt ℂ f 0)
    (p : ∀ᶠ z in 𝓝 0, f z ^3 + 15*f z = 11-621*z/184) :
    ∀ᶠ z in 𝓝 0, (f z ^2 + 5) * deriv f z = -207/184 ∧
      (f z ^2 + 5) * deriv (deriv f) z = -2*f z*(deriv f z)^2 := by
  have e : (fun z ↦ f z ^3 + 15*f z) =ᶠ[𝓝 0] (fun z ↦ 11-621*z/184) := p
  have a : (fun z ↦ (f z ^2 + 5) * deriv f z) =ᶠ[𝓝 0] (fun _ ↦ -207/184) := by
    filter_upwards [h.eventually_analyticAt,e.deriv] with z hz u
    have d := hz.differentiableAt.hasDerivAt
    rw [((d.fun_pow 3).fun_add (d.const_mul 15)).deriv,
      (((((hasDerivAt_id' z).const_mul 621).div_const 184)).const_sub 11).deriv] at u
    norm_num at u
    linear_combination u / 3
  filter_upwards [h.eventually_analyticAt,a,a.deriv] with z hz v u
  refine ⟨v,?_⟩
  have d := hz.differentiableAt.hasDerivAt
  rw [(((d.fun_pow 2).add_const 5).fun_mul hz.deriv.differentiableAt.hasDerivAt).deriv,
    deriv_const] at u
  norm_num at u
  linear_combination u

private lemma algebra {u d e : ℂ}
    (h0 : u^3+15*u = 11-621*z/184) (h1 : (u^2+5)*d = -207/184)
    (h2 : (u^2+5)*e = -2*u*d^2) :
    184^2*e = 11*184*(2*(z*e)+d) + (69*u+(-621)*(z*(d+z*e))) ∧
    184^2*(2*d^2+2*u*e) = 11*184*(2*(z*(2*d^2+2*u*e))+2*u*d) +
      (276*partner u+(-621)*(z*(2*u*d+z*(2*d^2+2*u*e)))) := by
  have t : u^2+5 ≠ 0 := fun j ↦ by rw [j] at h1; norm_num at h1
  have r : z = (11-u^3-15*u)*184/621 := by linear_combination 184/621 * h0
  have s : d = (-207/184)/(u^2+5) := (eq_div_iff t).mpr (by rw [mul_comm,h1])
  have p : e = (-2*u*d^2)/(u^2+5) := (eq_div_iff t).mpr (by rw [mul_comm,h2])
  rw [r,p,s,partner]
  constructor <;> field_simp <;> ring

private lemma theta_deriv (hz : AnalyticAt ℂ f z) :
    theta (theta f) z = z * (deriv f z + z*deriv (deriv f) z) := by
  unfold theta
  rw [((hasDerivAt_id' z).fun_mul hz.deriv.differentiableAt.hasDerivAt).deriv,one_mul]

public theorem equations (h : AnalyticAt ℂ f 0)
    (p : ∀ᶠ z in 𝓝 0, f z ^3 + 15*f z = 11-621*z/184) :
    Equation 69 f ∧ Equation 276 (fun z ↦ partner (f z)) := by
  constructor
  · filter_upwards [h.eventually_analyticAt,p,derivatives h p] with z hz v u
    rw [theta_deriv hz]
    exact (algebra v u.1 u.2).1
  · have w : deriv (fun z ↦ partner (f z)) =ᶠ[𝓝 0] (fun z ↦ 2*f z*deriv f z) := by
      filter_upwards [h.eventually_analyticAt] with z hz
      unfold partner
      rw [((hz.differentiableAt.hasDerivAt.fun_pow 2).add_const 10).deriv]
      norm_num
    filter_upwards [h.eventually_analyticAt,p,derivatives h p,w,w.deriv] with z hz v u m n
    have t : AnalyticAt ℂ (fun z ↦ partner (f z)) z := (hz.fun_pow 2).fun_add analyticAt_const
    have e : deriv (deriv (fun z ↦ partner (f z))) z =
        2*(deriv f z)^2 + 2*f z*deriv (deriv f) z := by
      rw [n,((hz.differentiableAt.hasDerivAt.const_mul 2).fun_mul
        hz.deriv.differentiableAt.hasDerivAt).deriv]
      ring
    rw [theta_deriv t,theta,e,m]
    exact (algebra v u.1 u.2).2

public theorem initial (h : AnalyticAt ℂ f 0)
    (p : ∀ᶠ z in 𝓝 0, f z ^3 + 15*f z = 11-621*z/184) :
    3*184*deriv f 0 = (-11)*f 0 + (-10)*partner (f 0) ∧
    3*184*deriv (fun z ↦ partner (f z)) 0 = 100*f 0 + (-22)*partner (f 0) := by
  have e := (derivatives h p).self_of_nhds.1
  have a : f 0 ^3 + 15*f 0 = 11 := by simpa using p.self_of_nhds
  have t : f 0 ^2 + 5 ≠ 0 := fun j ↦ by rw [j] at e; norm_num at e
  have b : 3*184*deriv f 0 = (-11)*f 0 + (-10)*partner (f 0) := by
    apply mul_left_cancel₀ t
    unfold partner
    linear_combination 552*e + (10*f 0 + 11)*a
  refine ⟨b,?_⟩
  unfold partner at b ⊢
  rw [((h.differentiableAt.hasDerivAt.fun_pow 2).add_const 10).deriv]
  norm_num
  linear_combination 2*f 0*b - 20*a

end Candidate.Cubic

end
end MandelbrotArea.Periods.RadialSum

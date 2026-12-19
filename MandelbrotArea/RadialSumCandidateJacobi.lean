module

public import MandelbrotArea.RadialSumCandidateCubic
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
# Integral recurrence for the first nonlinear correction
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

public theorem euler (h : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (theta f) n = (n:ℂ) * coeff f n := by
  cases n with
  | zero => simp [Reversion.zero,theta]
  | succ n => unfold theta; rw [Reversion.shift h.deriv,diff]; push_cast; rfl

public theorem theta_analytic (h : AnalyticAt ℂ f 0) : AnalyticAt ℂ (theta f) 0 :=
  analyticAt_id.fun_mul h.deriv

@[expose] public def scaled (f : ℂ → ℂ) (n : ℕ) :=
  3*184^n*(n.factorial:ℂ)*coeff f n

public theorem recurrence (h : AnalyticAt ℂ f 0) (p : Equation b f) (n : ℕ) :
    scaled f (n+2) = 11*(2*(n:ℂ)+1)*scaled f (n+1) +
      (b-621*(n:ℂ)^2)*scaled f n := by
  have e := coeff_congr p n
  have d := theta_analytic h.deriv
  have t := theta_analytic (theta_analytic h)
  rw [Reversion.scale h.deriv.deriv,
    coeff_add (analyticAt_const.fun_mul ((analyticAt_const.fun_mul d).fun_add h.deriv))
      ((analyticAt_const.fun_mul h).fun_add (analyticAt_const.fun_mul t)),
    Reversion.scale ((analyticAt_const.fun_mul d).fun_add h.deriv),
    coeff_add (analyticAt_const.fun_mul d) h.deriv,Reversion.scale d,euler h.deriv,
    coeff_add (analyticAt_const.fun_mul h) (analyticAt_const.fun_mul t),
    Reversion.scale h,Reversion.scale t,euler (theta_analytic h),euler h,
    diff,diff,diff] at e
  unfold scaled
  rw [Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast at *
  linear_combination 3*184^n*(n.factorial:ℂ)*e

public theorem scaled_one (f : ℂ → ℂ) : scaled f 1 = 3*184*deriv f 0 := by
  simp [scaled,coeff,iteratedDeriv_one]

/-- The two initial values determine every entry in a fixed integral basis. -/
@[expose] public def seq (k a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n+2 => 11*(2*(n:ℤ)+1)*seq k a b (n+1) + (k-621*(n:ℤ)^2)*seq k a b n

public theorem resolve (h : AnalyticAt ℂ f 0) {k a b c d : ℤ} {u v : ℂ}
    (p : Equation k f)
    (h₀ : 3*f 0 = a*u + b*v)
    (h₁ : 3*184*deriv f 0 = c*u + d*v) (n : ℕ) :
    scaled f n = seq k a c n * u + seq k b d n * v := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [scaled,Reversion.zero,seq] using h₀
  | one => simpa [scaled_one,seq] using h₁
  | more n ih jh =>
    rw [recurrence h p,ih,jh]
    simp only [seq]
    push_cast
    ring

@[expose] public def beta (n : ℕ) := seq 69 3 (-11) n - seq 276 0 100 n
@[expose] public def gamma (n : ℕ) := seq 69 0 (-10) n - seq 276 3 (-22) n

/-- Every positive coefficient at once. The multiplier is the original
variable, with no change of radius. -/
public theorem coefficient (l : Label) (n : ℕ) :
    (27*184^(n+1)*((n+1).factorial:ℂ)) * coeff l.branch.g (n+1) =
      beta (n+1) * base l + gamma (n+1) * partner (base l) := by
  obtain ⟨f,h,z,p,q⟩ := branch l
  let g := fun z ↦ partner (f z)
  have t : AnalyticAt ℂ g 0 := (h.fun_pow 2).fun_add analyticAt_const
  have e := equations h p
  have d := initial h p
  have u := resolve h e.1 (a:=3) (b:=0) (c:=-11) (d:=-10) (u:=f 0) (v:=g 0)
    (by simp) (by simpa using d.1) (n+1)
  have v := resolve t e.2 (a:=0) (b:=3) (c:=100) (d:=-22) (u:=f 0) (v:=g 0)
    (by simp) (by simpa using d.2) (n+1)
  have k : l.branch.g =ᶠ[𝓝 0] fun z ↦ (1/9)*f z + ((-1/9)*g z + (-2/3)) := q
  rw [coeff_congr k,coeff_add (analyticAt_const.fun_mul h)
    ((analyticAt_const.fun_mul t).fun_add analyticAt_const),
    coeff_add (analyticAt_const.fun_mul t) analyticAt_const,
    Reversion.scale h,Reversion.scale t,
    show coeff (fun _ ↦ (-2/3:ℂ)) (n+1) = 0 by simp [coeff,iteratedDeriv_const],
    ← z, beta,gamma]
  change _ = (_:ℂ) * f 0 + (_:ℂ) * g 0
  push_cast
  unfold scaled at u v
  linear_combination u - v

end Candidate.Cubic

end
end MandelbrotArea.Periods.RadialSum

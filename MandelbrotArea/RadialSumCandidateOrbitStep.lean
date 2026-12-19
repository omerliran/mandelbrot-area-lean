module

public import MandelbrotArea.RadialSumCandidateFourCertify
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
# Interval propagation for the orbit and the center derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Orbit

variable {a' d₀ d₁ C : ℂ} {R₀ R₁ S₀ S₁ T₀ T₁ L₀ L₁ A D ϵ : ℝ}

/-- Enclose the first-order jet of the critical orbit on a parameter disk.
`T₀` is the error of the affine approximation. `L₀` bounds the
dynamical derivative. `S₀` bounds the error in the parameter derivative. -/
public structure Enclosure (C : ℂ) (r : ℝ) (n : ℕ) (a d₀ : ℂ) (R₀ S₀ T₀ L₀ : ℝ) : Prop where
  orbit : ∀ t : ℂ, ‖t‖ ≤ r → ‖critical n (C+t) - a‖ ≤ R₀
  param : ∀ t : ℂ, ‖t‖ ≤ r → ‖deriv (critical n) (C+t) - d₀‖ ≤ S₀
  error : ∀ t : ℂ, ‖t‖ ≤ r → ‖critical n (C+t) - a - d₀*t‖ ≤ T₀
  dyn : ∀ t : ℂ, ‖t‖ ≤ r → ‖Periods.dyn (C+t) n‖ ≤ L₀
  first : ∀ t : ℂ, ‖t‖ ≤ r → ∀ i < n, critical i (C+t) ≠ 0

public theorem initial (C : ℂ) (r : ℝ) : Enclosure C r 0 C 1 r 0 0 1 := by
  constructor <;> simp [critical,dyn,orbit]

private lemma plus (a : ‖z‖ ≤ x) (b : ‖w‖ ≤ y) :
    ‖z+w‖ ≤ x+y := (norm_add_le _ _).trans (add_le_add a b)

private lemma times (a : ‖z‖ ≤ x) (b : ‖w‖ ≤ y) :
    ‖z*w‖ ≤ x*y := by
  rw [norm_mul]
  exact mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)

private lemma two : ‖(2:ℂ)‖ ≤ 2 := by norm_num

public theorem step
    (h : Enclosure C r n a d₀ R₀ S₀ T₀ L₀)
    (ha : R₀ < ‖a‖) (ha' : ‖a‖ ≤ A) (hd : ‖d₀‖ ≤ D)
    (e : ‖a^2+C-a'‖ ≤ ϵ) (f : ‖2*a*d₀+1-d₁‖ ≤ ϵ)
    (b : 2*A*R₀ + R₀*R₀ + r + ϵ ≤ R₁)
    (d : 2*(A+R₀)*S₀ + 2*R₀*D + ϵ ≤ S₁)
    (l : 2*A*T₀ + R₀*R₀ + ϵ + ϵ*r ≤ T₁)
    (m : 2*(A+R₀)*L₀ ≤ L₁) : Enclosure C r (n+1) a' d₁ R₁ S₁ T₁ L₁ := by
  constructor <;> intro t ht
  · rw [critical,show critical n (C+t)^2 + (C+t) - a' =
        2*a*(critical n (C+t)-a) + (critical n (C+t)-a)*(critical n (C+t)-a) +
        t + (a^2+C-a') by ring]
    have v := h.orbit t ht
    exact (plus (plus (plus (times (times two ha') v) (times v v)) ht) e).trans b
  · rw [param_succ]
    have v := h.orbit t ht
    have u := plus ha' v
    rw [add_sub_cancel] at u
    rw [show 2*critical n (C+t) * deriv (critical n) (C+t) + 1 - d₁ =
      2*critical n (C+t)*(deriv (critical n) (C+t)-d₀) +
      2*(critical n (C+t)-a)*d₀ + (2*a*d₀+1-d₁) by ring]
    exact (plus (plus (times (times two u) (h.param t ht))
      (times (times two v) hd)) f).trans d
  · rw [critical,show critical n (C+t)^2 + (C+t) - a' - d₁*t =
      2*a*(critical n (C+t)-a-d₀*t) + (critical n (C+t)-a)*(critical n (C+t)-a) +
        (a^2+C-a') + (2*a*d₀+1-d₁)*t by ring]
    have v := h.orbit t ht
    exact (plus (plus (plus (times (times two ha') (h.error t ht))
      (times v v)) e) (times f ht)).trans l
  · rw [dyn_succ]
    have u := plus ha' (h.orbit t ht)
    rw [add_sub_cancel] at u
    exact (times (times two u) (h.dyn t ht)).trans m
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|p
    · intro k
      have g := h.orbit t ht
      rw [k,zero_sub,norm_neg] at g
      exact ha.not_ge g
    · exact h.first t ht i p

open Four.Probe

/-- All inputs to this version of the induction step involve only
squared norms. Rational addresses and rounded orbit data suffice. -/
public theorem roundStep
    (h : Enclosure C r n a d₀ R₀ S₀ T₀ L₀)
    (a' d₁ : ℂ) (A D ϵ R₁ S₁ T₁ L₁ : ℝ)
    (ha : R₀^2 < Complex.normSq a) (ha' : Bound a A) (hd : Bound d₀ D)
    (e : Bound (a^2+C-a') ϵ) (f : Bound (2*a*d₀+1-d₁) ϵ)
    (b : 2*A*R₀ + R₀*R₀ + r + ϵ ≤ R₁)
    (d : 2*(A+R₀)*S₀ + 2*R₀*D + ϵ ≤ S₁)
    (l : 2*A*T₀ + R₀*R₀ + ϵ + ϵ*r ≤ T₁)
    (m : 2*(A+R₀)*L₀ ≤ L₁) : Enclosure C r (n+1) a' d₁ R₁ S₁ T₁ L₁ := by
  apply step h _ ha'.le hd.le e.le f.le b d l m
  by_contra! k
  rw [← Complex.sq_norm] at ha
  exact ha.not_ge (pow_le_pow_left₀ (norm_nonneg _) k _)

/-- A center with an upper bound on the magnitude of the derivative of
its multiplier coordinate. -/
@[expose] public def Certified (C : ℂ) (r : ℝ) (n : ℕ) (m : ℝ) :=
  ∃ z : ℂ, dist z C ≤ r ∧ critical n z = 0 ∧
    (∀ i < n, critical i z ≠ 0) ∧ ‖centerDerivative z n‖ ≤ m

public theorem finish (h : Enclosure C r n 0 d₀ R₀ S₀ T₀ L₀)
    (A D m : ℝ) (hr : 0 < r)
    (a : A^2 ≤ Complex.normSq d₀) (b : Bound d₀ D)
    (e : 2*T₀ < A*r) (k : 2*L₀*(D+S₀) ≤ m) : Certified C r n m := by
  have l : A ≤ ‖d₀‖ := by apply le_of_sq_le_sq _ (norm_nonneg _); rwa [Complex.sq_norm]
  have p : DifferentiableOn ℂ (fun t ↦ critical n (C+t)) (closedBall 0 r) :=
    ((critical_entire _).comp (differentiable_const _ |>.add differentiable_id)).differentiableOn
  have q : ∀ t : ℂ, ‖t‖ ≤ r → ‖critical n (C+t)-d₀*t‖ ≤ T₀ := by
    simpa using h.error
  obtain ⟨t,u,v⟩ := Four.zero hr p q (e.trans_le (mul_le_mul_of_nonneg_right l hr.le))
  refine ⟨C+t,by simpa [dist_eq_norm] using u,v,h.first t u,?_⟩
  have z := plus b.le (h.param t u)
  rw [add_sub_cancel] at z
  exact (times (times two (h.dyn t u)) z).trans k

end Candidate.Orbit

end
end MandelbrotArea.Periods.RadialSum

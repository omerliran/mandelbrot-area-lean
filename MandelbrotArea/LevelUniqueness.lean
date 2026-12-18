module

public import MandelbrotArea.LevelDomain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# A bound on the logarithm from uniqueness of contacts in each connected part of a half-plane preimage
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)

@[expose] public def LocalContact (h : ℂ → ℂ) (a : ℂ) (R : ℝ) :=
  ∀ U : Set ℂ, IsOpen U → IsPreconnected U → U ⊆ closedBall a R →
    (∀ x ∈ U, (h x).re < 1) → ∀ v ∈ U, ∀ w ∈ U, exp (h v) = 1 → exp (h w) = 1 → v = w

public theorem local_control (u : AnalyticOnNhd ℂ h (closedBall a R)) (p : 0 < R)
    (v : exp (h a) = 1) (k : LocalContact h a R) :
    R*‖deriv h a‖ ≤ 163840 ∧
    ∀ z ∈ ball a (R/10^9), 2*‖exp (h z)-1‖ < 1 := by
  obtain ⟨z,d,M,m⟩ := peak u p (real_zero v)
  have b : M < 163840 := by
    by_contra! l
    obtain ⟨U,o,c,s,f,x,g,y,j,r,t,e⟩ := m.domain l
    exact e (k U o c s f x g y j r t)
  constructor
  · have q := m.top a ⟨mem_closedBall_self p.le,real_zero v⟩
    simpa using q.trans b.le
  intro y hy
  have l : closedBall a (2*(R/4)) ⊆ closedBall a R := closedBall_subset_closedBall (by linarith)
  have q (x) (hx : x ∈ level h a (2*(R/4))) : ‖deriv h x‖ ≤ 327680/R := by
    have d := m.top x ⟨l hx.1,hx.2⟩
    rw [le_div_iff₀ p]
    linarith only [d,b,mul_le_mul_of_nonneg_right (mem_closedBall.mp hx.1)
      (norm_nonneg (deriv h x))]
  have w := mem_ball.mp hy
  have c := increment (u.mono l) (by positivity) (real_zero v) (by positivity) q
    (mem_closedBall.mpr (by linarith only [p,w] : dist y a ≤ R/4/2))
  have t : ‖h y-h a‖ ≤ 1/8 := by
    apply c.trans
    rw [dist_comm]
    field_simp
    linarith only [p,w]
  have s := Complex.norm_exp_sub_one_le (show ‖h y-h a‖ ≤ 1 by linarith)
  rw [Complex.exp_sub,v,div_one] at s
  linarith only [s,t]

end
end MandelbrotArea.LevelLog

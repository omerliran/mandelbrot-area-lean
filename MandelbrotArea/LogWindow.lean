module

public import MandelbrotArea.LevelUniqueness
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
# Large logarithmic variation gives a univalent disk of prescribed size
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)
open Periods.Renorm

/-- A disk in the logarithm plane centered on the imaginary axis. -/
public structure Window (h : ℂ → ℂ) (a : ℂ) (R : ℝ) (z : ℂ) (U : Set ℂ) : Prop where
  level : z.re = 0
  op : IsOpen U
  sub : U ⊆ closedBall a R
  hol : AnalyticOnNhd ℂ h U
  inj : InjOn h U
  covers : ball z 128 ⊆ h '' U

variable {U : Set ℂ}

public lemma Peak.window (m : Peak h a R z d M) (l : 10^7 ≤ M) :
    Window h a R (h z) (ball z (d/2048)) := by
  have e : 0 < M := by linarith
  have t : ball z (d/2048) ⊆ closedBall a R :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith only [m.ge])).trans m.sub)
  have q := Schottky.injective (m.regular.mono t) (m.slope e) (fun _ ↦ m.variation e)
  refine ⟨m.at_level.2,isOpen_ball,t,m.regular.mono t,q,?_⟩
  exact (ball_subset_ball (by linarith only [l,m.high])).trans (koebe_quarter' (m.regular.mono t) q)

public theorem small_or_window (u : AnalyticOnNhd ℂ h (closedBall a R)) (p : 0 < R)
    (v : exp (h a) = 1) :
    (∀ z ∈ ball a (R/10^13), 64 * ‖exp (h z)-1‖ < 1) ∨
      ∃ z U, Window h a R z U := by
  obtain ⟨z,d,M,m⟩ := peak u p (real_zero v)
  rcases le_or_gt (10^7) M with l|l
  · exact .inr ⟨_,_,m.window l⟩
  left
  intro y hy
  have b : closedBall a (2*(R/4)) ⊆ closedBall a R := closedBall_subset_closedBall (by linarith)
  have q (x) (hx : x ∈ level h a (2*(R/4))) : ‖deriv h x‖ ≤ 2*10^7/R := by
    have e := m.top x ⟨b hx.1,hx.2⟩
    rw [le_div_iff₀ p]
    linarith only [e,l,mul_le_mul_of_nonneg_right (mem_closedBall.mp hx.1)
      (norm_nonneg (deriv h x))]
  have w := mem_ball.mp hy
  have c := increment (u.mono b) (by positivity) (real_zero v) (by positivity) q
    (mem_closedBall.mpr (by linarith only [p,w] : dist y a ≤ R/4/2))
  have t : ‖h y-h a‖ ≤ 1/1024 := by
    apply c.trans
    rw [dist_comm]
    field_simp
    linarith only [p,w]
  have s := Complex.norm_exp_sub_one_le (show ‖h y-h a‖ ≤ 1 by linarith)
  rw [Complex.exp_sub,v,div_one] at s
  linarith only [s,t]

end
end MandelbrotArea.LevelLog

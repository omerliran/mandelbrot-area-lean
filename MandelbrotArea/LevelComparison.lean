module

public import MandelbrotArea.LevelContacts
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
# Slow variation of a second exponential near the two preimages

A level derivative bound at the preimages of one extends to the whole
level set as long as the bound exceeds a fixed absolute threshold.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)

public theorem extend (u : AnalyticOnNhd ℂ g (closedBall a R)) (p : 0 < R)
    (e : (g a).re = 0) (k : 163840 ≤ B)
    (l : ∀ w ∈ closedBall a R, exp (g w) = 1 → 4*((R-dist w a)*‖deriv g w‖) ≤ B)
    (w : ℂ) (b : w ∈ level g a R) : (R-dist w a)*‖deriv g w‖ ≤ B := by
  obtain ⟨z,d,M,m⟩ := peak u p e
  refine (m.top w b).trans ?_
  by_cases t : 163840 ≤ M
  · obtain ⟨v,_,s,_,_⟩ := m.contacts t
    obtain ⟨q,j⟩ := m.contact_level t s
    exact j.trans (l v q.1 s.value)
  · linarith

namespace Peak
variable (m : Peak h a R z d M) (l : 163840 ≤ M) (k : Contact h z b)
include m l k

public lemma fits : closedBall b (2*(320/‖deriv h z‖)) ⊆ closedBall z (d/2) := by
  have q := m.room l
  apply closedBall_subset_closedBall'
  rw [show 320/‖deriv h z‖ = 4*(80/‖deriv h z‖) by ring]
  linarith only [m.ge,q,mem_ball.mp k.near]

omit m l in
public lemma away (v : Contact h z c) : c ∈ ball b (160/‖deriv h z‖) :=
  mem_ball.mpr (by rw [show 160/‖deriv h z‖ = 2*(80/‖deriv h z‖) by ring]; linarith only [mem_ball.mp k.near,mem_ball.mp v.near,
    dist_triangle_right c b z])

public lemma small (u : AnalyticOnNhd ℂ g (closedBall a R)) (e : exp (g b) = 1)
    (v : ∀ w ∈ level g a R, (R-dist w a)*‖deriv g w‖ ≤ M/65536)
    (t : y ∈ ball b (160/‖deriv h z‖)) : 2*‖exp (g y)-1‖ < 1 := by
  have o := m.slope (by linarith)
  have s := (m.fits l k).trans m.sub
  have i : ‖g y - g b‖ ≤ 8*(‖deriv h z‖/32768)*dist b y := by
    refine increment (u.mono s) (by positivity) (real_zero e) (by positivity) ?_
      (mem_closedBall.mpr (by rw [show 320/‖deriv h z‖/2 = 160/‖deriv h z‖ by ring]; exact (mem_ball.mp t).le))
    intro w hw
    have q := v w ⟨s hw.1,hw.2⟩
    have f := m.margin (m.fits l k hw.1)
    rw [m.high] at q
    apply le_of_mul_le_mul_left _ (m.pos (by linarith))
    linarith only [q,mul_le_mul_of_nonneg_right f (norm_nonneg (deriv g w))]
  have j : ‖g y-g b‖ ≤ 1/16 := by
    have a := (lt_div_iff₀ o).mp (mem_ball.mp t)
    rw [dist_comm] at i
    linarith only [i,a]
  have r := Complex.norm_exp_sub_one_le (show ‖g y-g b‖ ≤ 1 by linarith only [j])
  rw [Complex.exp_sub,e,div_one] at r
  linarith only [r,j]

end Peak

end
end MandelbrotArea.LevelLog

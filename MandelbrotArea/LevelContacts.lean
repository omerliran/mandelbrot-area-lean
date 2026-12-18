module

public import MandelbrotArea.LevelScreen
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
# Two regular preimages of one near a large maximum
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp I)

public lemma pair (e : z.re = 0) :
    ∃ u v : ℂ, u ∈ ball z 20 ∧ v ∈ ball z 20 ∧ exp u = 1 ∧ exp v = 1 ∧ u ≠ v := by
  let n := ⌊z.im/(2*π)⌋
  let t : ℂ := 2 * (π:ℂ) * I
  let w := (n:ℂ)*t
  have p : 0 < 2*π := by positivity
  have l : n*(2*π) ≤ z.im := (le_div_iff₀ p).mp (Int.floor_le _)
  have m : z.im < ((n:ℝ)+1)*(2*π) := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  have b : dist w z ≤ 8 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [w,t,e]
    exact abs_le.mpr ⟨by linarith [Real.pi_lt_four],by linarith⟩
  have q : ‖t‖ = 2*π := by simp [t]
  have h : exp w = 1 := by
    rw [show w = (n:ℂ)*t from rfl,Complex.exp_int_mul,
      show exp t = 1 from Complex.exp_two_pi_mul_I,one_zpow]
  refine ⟨w,w+t,mem_ball.mpr (by linarith),mem_ball.mpr ?_,h,
    by rw [Complex.exp_add,h,one_mul]; exact Complex.exp_two_pi_mul_I,?_⟩
  · have v : dist (w+t) w = 2*π := by rw [dist_eq_norm,add_sub_cancel_left,q]
    linarith [dist_triangle (w+t) w z,Real.pi_lt_four]
  · intro d
    have y := add_eq_left.mp d.symm
    exact (norm_pos_iff.mp (p.trans_eq q.symm)) y

public structure Contact (h : ℂ → ℂ) (z : ℂ) (b : ℂ) : Prop where
  value : exp (h b) = 1
  near : b ∈ ball z (80/‖deriv h z‖)
  slope : ‖deriv h z‖/2 ≤ ‖deriv h b‖

public lemma real_zero (e : exp z = 1) : z.re = 0 := by
  have t := congrArg norm e
  rwa [Complex.norm_exp,norm_one,Real.exp_eq_one_iff] at t

namespace Peak
variable (m : Peak h a R z d M)
include m

public lemma room (l : 163840 ≤ M) : 80 / ‖deriv h z‖ ≤ d/2048 :=
  (div_le_iff₀ (m.slope (by linarith))).mpr (by linarith only [l,m.high])

public lemma around (l : 163840 ≤ M) (t : b ∈ ball z (80 / ‖deriv h z‖)) :
    ‖deriv h z‖/2 ≤ ‖deriv h b‖ := by
  have y := m.variation (by linarith) (ball_subset_ball (m.room l) t)
  rw [norm_sub_rev] at y
  linarith [norm_sub_norm_le (deriv h z) (deriv h b)]

public theorem contacts (l : 163840 ≤ M) :
    ∃ b c, Contact h z b ∧ Contact h z c ∧ b ≠ c := by
  obtain ⟨u,v,s,t,f,g,e⟩ := pair m.at_level.2
  obtain ⟨b,hb,rfl⟩ := m.screen l s
  obtain ⟨c,hc,rfl⟩ := m.screen l t
  exact ⟨b,c,⟨f,hb,m.around l hb⟩,⟨g,hc,m.around l hc⟩,fun eq ↦ e (congrArg h eq)⟩

public lemma contact_level (l : 163840 ≤ M) (k : Contact h z b) :
    b ∈ level h a R ∧ M ≤ 4*((R-dist b a)*‖deriv h b‖) := by
  have o : b ∈ closedBall z (d/2) := by
    rw [mem_closedBall]; linarith only [m.ge,m.room l,mem_ball.mp k.near]
  refine ⟨⟨m.sub o,real_zero k.value⟩,?_⟩
  have q := mul_le_mul (m.margin o) k.slope (half_pos (m.slope (by linarith))).le
    ((half_pos (m.pos (by linarith))).le.trans (m.margin o))
  linarith only [q,m.high]

end Peak

end
end MandelbrotArea.LevelLog

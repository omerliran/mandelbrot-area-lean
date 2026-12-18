module

public import MandelbrotArea.LevelBound
public import MandelbrotArea.BlochDisk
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
# Maximizing the derivative on a real level set
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

public structure Peak (h : ℂ → ℂ) (a : ℂ) (R : ℝ) (z : ℂ) (d M : ℝ) : Prop where
  regular : AnalyticOnNhd ℂ h (closedBall a R)
  at_level : z ∈ level h a R
  depth : d = R - dist z a
  high : M = d*‖deriv h z‖
  top : ∀ b ∈ level h a R, (R-dist b a)*‖deriv h b‖ ≤ M

public lemma peak (u : AnalyticOnNhd ℂ h (closedBall a R)) (p : 0 < R)
    (v : (h a).re = 0) : ∃ z d M, Peak h a R z d M := by
  let F := fun z ↦ (R-dist z a)*‖deriv h z‖
  have c : ContinuousOn F (level h a R) :=
    (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul
      (u.deriv.continuousOn.norm.mono (fun _ v ↦ v.1))
  obtain ⟨z,hz,b⟩ := (compact_level u).exists_isMaxOn
    ⟨a,mem_closedBall_self p.le,v⟩ c
  exact ⟨z,_,_,u,hz,rfl,rfl,b⟩

namespace Peak
variable (m : Peak h a R z d M)
include m

public lemma ge : 0 ≤ d := m.depth.symm ▸ sub_nonneg.mpr (mem_closedBall.mp m.at_level.1)

public lemma pos (l : 0 < M) : 0 < d :=
  pos_of_mul_pos_left (l.trans_eq m.high) (norm_nonneg _)

public lemma slope (l : 0 < M) : 0 < ‖deriv h z‖ :=
  pos_of_mul_pos_right (l.trans_eq m.high) m.ge

public lemma margin (k : y ∈ closedBall z (d/2)) : d/2 ≤ R - dist y a := by
  linarith only [m.depth,mem_closedBall.mp k,dist_triangle y z a]

public lemma sub : closedBall z (d/2) ⊆ closedBall a R := by
  intro y b
  rw [mem_closedBall]
  linarith only [m.margin b,m.ge]

public lemma lower_level (l : 0 < M) (k : y ∈ level h z (d/2)) :
    ‖deriv h y‖ ≤ 2*‖deriv h z‖ := by
  apply le_of_mul_le_mul_left _ (m.pos l)
  have r := m.top y ⟨m.sub k.1,k.2⟩
  rw [m.high] at r
  linarith only [r,mul_le_mul_of_nonneg_right (m.margin k.1) (norm_nonneg (deriv h y))]

public lemma size (l : 0 < M) (k : y ∈ closedBall z (d/8)) :
    ‖h y - h z‖ ≤ 2*d*‖deriv h z‖ := by
  have p := m.pos l
  have o := m.slope l
  rw [show d/8 = d/4/2 by ring] at k
  have e : 2*(d/4) = d/2 := by ring
  have t := increment (r := d/4) (B := 2*‖deriv h z‖)
    (a := z) (h := h) (by rw [e]; exact m.regular.mono m.sub) (by positivity)
    m.at_level.2 (by positivity) (by rw [e]; exact fun _ ↦ m.lower_level l) k
  rw [dist_comm] at t
  linarith only [t,mul_le_mul_of_nonneg_left (mem_closedBall.mp k) o.le]

end Peak

end
end MandelbrotArea.LevelLog

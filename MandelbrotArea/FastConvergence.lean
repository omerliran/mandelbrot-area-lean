module

public import MandelbrotArea.RepeatSpacing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform convergence on disks centered at a periodic parameter

On any disk in M centered at a period-q center, the difference of
successive q-step critical values has a zero of order at least j+1.
The higher order Schwarz inequality gives a geometric convergence
rate throughout the disk.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

open Asymptotics

@[expose] public def stage (n k : ℕ) (c : ℂ) := ((quad c)^[n+1])^[k] 0

@[expose] public def jump (n k : ℕ) (c : ℂ) := stage n (k+1) c - stage n k c

@[expose] public def slope (n k : ℕ) (c : ℂ) :=
  secant c (stage n (k+1) c) (stage n k c) (n+1)

public lemma stage_succ (n k : ℕ) (c : ℂ) :
    stage n (k+1) c = (quad c)^[n+1] (stage n k c) := iterate_succ_apply' _ _ _

public lemma stage_analytic (n k : ℕ) (c : ℂ) : AnalyticAt ℂ (stage n k) c := by
  have e : stage n k = fun z ↦ (orbit z 0 ((n+1)*k)).1 := by
    ext z : 1
    rw [(state _ _ _).1,iterate_mul,stage]
  rw [e]
  exact (position analyticAt_id analyticAt_const _).1

public lemma jump_analytic (n k : ℕ) (c : ℂ) : AnalyticAt ℂ (jump n k) c :=
  (stage_analytic n (k+1) c).sub (stage_analytic n k c)

public lemma stage_zero (e : critical n a = 0) (k : ℕ) : stage n k a = 0 :=
  (show IsFixedPt ((quad a)^[n+1]) 0 from (zero_start a n).trans e).iterate k

public lemma jump_zero (e : critical n a = 0) (k : ℕ) : jump n k a = 0 := by
  rw [jump,stage_zero e,stage_zero e,sub_self]

public lemma slope_zero (e : critical n a = 0) (k : ℕ) : slope n k a = 0 := by
  rw [slope,stage_zero e,stage_zero e,secant_diag,(orbit_from_zero _ _).2]

public lemma jump_succ (n k : ℕ) (c : ℂ) :
    jump n (k+1) c = slope n k c * jump n k c := by
  have t := secant_id c (stage n (k+1) c) (stage n k c) (n+1)
  rw [(state _ _ _).1,(state _ _ _).1,← stage_succ,← stage_succ] at t
  exact t

public theorem order (e : critical n a = 0) (k : ℕ) :
    jump n k =o[𝓝 a] (fun z ↦ ‖z-a‖^k) := by
  induction k with
  | zero =>
    simp only [pow_zero,isLittleO_one_iff]
    simpa only [jump_zero e] using (jump_analytic n 0 a).continuousAt.tendsto
  | succ k ih =>
    have h : AnalyticAt ℂ (slope n k) a :=
      (quotients analyticAt_id (stage_analytic n (k+1) a) (stage_analytic n k a) _).1
    have l := h.differentiableAt.isBigO_sub.norm_right
    simp only [slope_zero e,sub_zero] at l
    exact (l.mul_isLittleO ih).congr' (Eventually.of_forall fun z ↦ (jump_succ n k z).symm)
      (Eventually.of_forall fun z ↦ (pow_succ' ‖z-a‖ k).symm)

public lemma stage_bound (h : c ∈ M) (n k : ℕ) : ‖stage n k c‖ ≤ 2 := by
  rw [stage,← iterate_mul]
  cases (n+1)*k with
  | zero => simp
  | succ j => rw [zero_start]; exact critical_bound h _

public theorem fast (e : critical n a = 0) (v : ball a r ⊆ M) (m : c ∈ ball a r) (k : ℕ) :
    ‖jump n k c‖ ≤ 4 * (dist c a / r) ^ (k+1) := by
  have b : MapsTo (jump n k) (ball a r) (closedBall (jump n k a) 4) := by
    intro z hz
    rw [mem_closedBall,jump_zero e,dist_zero_right,jump]
    exact (norm_sub_le _ _).trans (by linarith [stage_bound (v hz) n (k+1),stage_bound (v hz) n k])
  have y := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=k)
    (fun z _ ↦ (jump_analytic _ _ z).differentiableAt.differentiableWithinAt) b
    (by simp only [jump_zero e,sub_zero]; exact order e k) m
  rwa [jump_zero e,dist_zero_right] at y

end
end MandelbrotArea.Periods.ReturnRatio

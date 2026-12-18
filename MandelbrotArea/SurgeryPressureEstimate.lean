module

public import MandelbrotArea.SurgeryPressureLog
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Unconditional positive pressure bound in every admissible annulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


namespace Test
variable (U₀ : Test c n H R T t x)
include U₀

public theorem transfer
    (e : B*dist c (central H).val = 10^29*T^3*toll c n H R*t) :
    ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
      Real.exp B * ‖Crowd.outside c n (complete n H) R x‖ := by
  have a := U₀.positive
  have q := one_pos.trans_le U₀.path.large
  have b := U₀.path.toll_pos
  have j : 0 ≤ B := nonneg_of_mul_nonneg_left (e.ge.trans' (by positivity))
    (center_dist_pos U₀.path.outside H)
  by_cases w : ‖Crowd.outside c n (complete n H) R x‖ ≤
      Real.exp (10^28*T^2*toll c n H R)
  · refine U₀.path.shift a U₀.radial U₀.step (by positivity) w j ?_
    linarith only [e,mul_le_mul_of_nonneg_right U₀.path.large
      (show 0 ≤ T^2*toll c n H R*t by positivity),
      show 0 ≤ T^3*toll c n H R*t by positivity]
  exact (U₀.path.center.trans (not_le.mp w).le).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp j))

public theorem estimate :
    (strength c n H R t + times n H) * dist c (central H).val ≤
      10^30*T^3*toll c n H R*t := by
  let B := 10^29*T^3*toll c n H R*t / dist c (central H).val
  have e : B*dist c (central H).val = 10^29*T^3*toll c n H R*t :=
    div_mul_cancel₀ _ U₀.distance.ne'
  have v := U₀.log_estimate (U₀.transfer e)
  have y := (TwoScale.Path.count_le c n R).trans U₀.path.burden_le
  have j := mul_pos U₀.path.toll_pos U₀.positive
  linarith only [v,e,j,mul_le_mul_of_nonneg_right y U₀.positive.le,
    le_mul_of_one_le_left j.le (one_le_pow₀ U₀.path.large (n:=3))]

public theorem record (l : 1 ≤ C) (m : Low c C n) :
    (strength c n H R t + times n H) * dist c (central H).val ≤
      10^29*T^3*burden c n C R*t := by
  let A := Strip.weight c n R
  have p := U₀.path
  have u : Prefix.Data c n H C R T A :=
    ⟨p.support,l,m,p.nearest.1,p.large,p.margin⟩
  let B := 40*T^2*Strip.budget c n R C T A*t/dist c (central H).val
  have e : B*dist c (central H).val = 40*T^2*Strip.budget c n R C T A*t :=
    div_mul_cancel₀ _ U₀.distance.ne'
  have w := U₀.log_estimate (u.shift U₀.positive U₀.radial U₀.step e)
  have k := Prefix.cost_le p.outside p.nearest l p.large p.small p.closer.le
  change Prefix.cost c n C R T A ≤ 10^28*T^3*burden c n C R at k
  rw [Prefix.cost] at k
  have y : Strip.weight c n R ≤ burden c n C R := by
    have a := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n:=3)) l)
    unfold burden
    linarith only [a]
  have j := mul_pos (one_pos.trans_le (Shell.burden_one c n R l)) U₀.positive
  linarith only [w,e,j,mul_le_mul_of_nonneg_right k U₀.positive.le,
    mul_le_mul_of_nonneg_right y U₀.positive.le,
    le_mul_of_one_le_left j.le (one_le_pow₀ p.large (n:=3))]

end Test

end Pressure

end
end MandelbrotArea.Periods.Surgery

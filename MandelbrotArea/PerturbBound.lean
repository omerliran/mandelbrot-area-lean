module

public import MandelbrotArea.PerturbExcess
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Explicit all-period bounds and a single limit for the unweighted sum
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

public lemma allowance_eq : allowance = 16*π := by
  rw [allowance,measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num),ENNReal.coe_toReal,NNReal.coe_real_pi]
  ring

public theorem explicit (p : 0 < r) (v : r < 1) (u : Step H 128 (r/8)) :
    totalError H ≤ 64*π*r ∧ atomError H ≤ 128*π*r ∧
      ‖localTotal H - radialTotal‖ ≤ 128*π*r := by
  have b := (all_periods p v u).2
  rw [allowance_eq] at b
  have k : atomError H ≤ 128*π*r := by linarith only [(variation H).2,b]
  exact ⟨by linarith only [b],k,(sum_bound H).trans k⟩

public theorem finite_window (p : 0 < r) (v : r < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ}, Window H R → B ≤ R*jac H →
      |volume.real (attractors H) - volume.real attracting| ≤ 64*π*r ∧
      totalError H ≤ 64*π*r ∧ atomError H ≤ 128*π*r ∧
      ‖localTotal H - radialTotal‖ ≤ 128*π*r := by
  obtain ⟨B,l,h⟩ := Shape.step (by positivity : 0 < r/8) (by norm_num : (0:ℝ) < 128)
  obtain ⟨C,_,g⟩ := Shape.step (by norm_num : 0 < (1:ℝ)/4) (by norm_num : (0:ℝ) < 4)
  refine ⟨max B C,l.trans_le (le_max_left _ _),?_⟩
  intro H R w m
  have t := explicit p v (h w (max_le_iff.mp m).1)
  exact ⟨(abs_sum ((complete (g w (max_le_iff.mp m).2)).sub original_sum.1)).trans t.1,t⟩

public theorem one_limit {ι : Type*} {l : Filter ι}
    {C : ι → ↑components} {radii : ι → ℝ}
    (v : ∀ᶠ i in l, Window (C i) (radii i))
    (h : Tendsto (fun i ↦ radii i * jac (C i)) l atTop) :
    Tendsto (fun i ↦ (-2:ℂ) * (volume.real (attractors (C i)) : ℂ))
      l (𝓝 (∑' w : UnitPoint, scaledRadial w.val)) := by
  refine (unweighted v h).2.congr' ?_
  filter_upwards [late v h] with i t
  rw [(local_total (C i)).tsum_eq,union_slices t]

end
end MandelbrotArea.Periods.Perturbation

module

public import MandelbrotArea.PerturbReverse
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
# Linear deformation of every sufficiently isolated scaled return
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

@[expose] public def bend (H : ↑components) (r : ℝ) (e : ℂ) (z : ℂ × ℂ) :=
  plain z + e / r * (kernel H z - plain z)

public lemma bend_zero (H : ↑components) (r : ℝ) : quadratic (bend H r 0) := by
  intro s
  ext x : 1
  simp [act,bend,plain,quad]

public lemma bend_end (H : ↑components) (p : 0 < r) : bend H r r = kernel H := by
  funext z
  have q : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  rw [bend,div_self q,one_mul,add_sub_cancel]

public lemma deformation (p : 0 < r) (u : Step H 128 (r/8)) :
    Deformation (bend H r) := by
  have a (e : ℂ) (s : ℂ) (hs : ‖s‖ ≤ 128) (b : ℂ) :
      AnalyticAt ℂ (uncurry (bend H r)) (e,s,b) := by
    have d : Shape.scale H (lift H s) ≠ 0 := u.regular _ (by rwa [project_lift])
    have b' : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ ↦ plain z.2) (e,s,b) :=
      (analyticAt_snd.comp analyticAt_snd).add (analyticAt_fst.comp analyticAt_snd)
    have k : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ ↦ kernel H z.2) (e,s,b) :=
      (kernel_analytic d b).comp_of_eq
        (show AnalyticAt ℂ Prod.snd (e,s,b) from analyticAt_snd) rfl
    exact b'.add (analyticAt_fst.div_const.mul (k.sub b'))
  refine ⟨fun e he ↦ ⟨?_,?_⟩,fun e _ s hs b _ ↦ a e s hs b⟩
  · intro s hs b _
    exact (a e s hs b).comp_of_eq (show AnalyticAt ℂ (fun z ↦ (e,z)) (s,b)
      from analyticAt_const.prod analyticAt_id) rfl
  intro s hs b hb
  have v : ‖kernel H (s,b)-plain (s,b)‖ ≤ r/8 := by
    unfold plain
    rw [← sub_sub]
    exact scaled_error u hs _ hb
  have w : bend H r e (s,b)-b-s = e/r * (kernel H (s,b)-plain (s,b)) := by
    unfold bend plain;ring
  rw [w,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact (mul_le_mul (div_le_div_of_nonneg_right he p.le) v (norm_nonneg _) (by positivity)).trans
    (by field_simp;norm_num)

@[expose] public def totalError (H : ↑components) :=
  ∑' k, |localArea H k - Periods.area k|

public theorem all_periods (p : 0 < r) (v : r < 1) (u : Step H 128 (r/8)) :
    Summable (fun k ↦ |localArea H k - Periods.area k|) ∧ totalError H ≤ 4*allowance*r := by
  have d := deformation p u
  obtain ⟨A⟩ := d.atlas (bend_zero _ _)
  have l : ‖(r:ℂ)‖ < 1 := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  have h := d.small _ l.le
  have t := A.period_error l
  rw [bend_end H p] at h t
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,exact_slice u h] at t
  exact t

end
end MandelbrotArea.Periods.Perturbation

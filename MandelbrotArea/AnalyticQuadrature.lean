module

public import MandelbrotArea.KernelAnalytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A real analytic integrand for exponential samples
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public lemma road_regular (a s : ℝ) (p : t ∈ Ico (0:ℝ) 1) :
    AnalyticAt ℝ (fun x ↦ pt (road a x) s) t ∧ AnalyticAt ℝ weight t := by
  have q : AnalyticAt ℝ (fun x : ℝ ↦ 1-x) t := analyticAt_const.sub analyticAt_id
  have m : 1-t ≠ 0 := (sub_pos.mpr p.2).ne'
  have r : AnalyticAt ℝ (road a) t :=
    analyticAt_const.add (analyticAt_id.div q m)
  have v : AnalyticAt ℝ (fun x ↦ (road a x:ℂ)) t :=
    (Complex.ofRealCLM.analyticAt _).comp r
  exact ⟨v.add analyticAt_const,analyticAt_const.div (q.pow 2) (pow_ne_zero _ m)⟩

public lemma wall_regular (a t : ℝ) : AnalyticAt ℝ (fun x ↦ pt a (wall x)) t := by
  have q : AnalyticAt ℝ wall t := (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  have v : AnalyticAt ℝ (fun x ↦ (wall x:ℂ)) t := (Complex.ofRealCLM.analyticAt _).comp q
  exact analyticAt_const.add (v.mul analyticAt_const)

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

public theorem regular : AnalyticOnNhd ℝ d.integrand (Ico 0 1) := by
  intro t p
  have route (s : ℝ) (e : |s| = 1) : AnalyticAt ℝ (d.route s) t := by
    obtain ⟨u,v⟩ := road_regular d.start s p
    have q := (d.road_analytic e p).restrictScalars (𝕜:=ℝ)
    exact v.smul (q.comp (f:=fun t ↦ pt (road d.start t) s) u)
  have w : AnalyticAt ℝ d.side t := (analyticAt_const (v:=(2:ℝ))).smul
    (((d.wall_analytic p).restrictScalars (𝕜:=ℝ)).comp
      (f:=fun t ↦ pt d.start (wall t)) (wall_regular d.start t))
  have b : AnalyticAt ℝ d.integrandC t :=
    ((route (-1) (by norm_num)).sub (route 1 (by norm_num))).sub (analyticAt_const.mul w)
  exact ((Complex.imCLM.analyticAt _).comp b).div analyticAt_const (by
    exact mul_ne_zero (by norm_num) Real.pi_ne_zero)

public theorem quadrature (h : HasSum (fun n : ℕ ↦ Real.exp (F n)) a) :
    AnalyticOnNhd ℝ d.integrand (Ico 0 1) ∧ MeasureTheory.IntegrableOn d.integrand (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, d.integrand t) = a := ⟨d.regular,d.unit h⟩

end Extension

end
end MandelbrotArea.AnalyticSum

module

public import MandelbrotArea.RealFormula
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
## Real arguments with analytic control
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

variable {F G H : ℝ → ℝ}

open scoped ComplexConjugate

@[expose] public def phase (x y : ℝ) : ℝ := ((x:ℂ)+(y:ℂ)*I).arg

public lemma phase_eq (p : 0 < x) :
    (Complex.log ((x:ℂ)+(t:ℂ)*I) - Complex.log ((x:ℂ)-(t:ℂ)*I))/(2*I)
       = ↑(phase x t) := by
  let w := (x:ℂ)+(t:ℂ)*I
  have h : conj w = (x:ℂ)-(t:ℂ)*I := by simp [w,sub_eq_add_neg]
  have q : w.arg < π := Complex.arg_lt_pi_iff.mpr (.inl (by simpa [w] using p.le))
  rw [← h,Complex.log_conj _ q.ne,Complex.sub_conj,Complex.log_im]
  unfold phase
  push_cast
  rw [div_eq_iff (by simp : (2:ℂ)*I ≠ 0)]
  ring

@[expose] public def Extension.phase (d : Extension F) (e : Extension G)
    (p : ∀ {r x : ℝ}, 2 ≤ r → |x| ≤ r → 1 ≤ F x * r^n) :
    Extension (fun t ↦ AnalyticSum.phase (F t) (G t)) := by
  have u : Away (fun z ↦ d.fn z+e.fn z*I) n := by
    intro r x b v
    simpa only [d.real,e.real,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero,Complex.ofReal_re] using p b v
  have v : Away (fun z ↦ d.fn z-e.fn z*I) n := by
    intro r x b v
    simp only [d.real,e.real,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,sub_zero,Complex.ofReal_re]
    exact p b v
  let i := e.scale.mul (Bound.constant I)
  have t := e.form.mul Formula.i
  have v' := ((d.form.add t).log.sub (d.form.sub t).log).div (Formula.two.mul Formula.i)
  refine ⟨_,(((d.scale.add i).log u).sub ((d.scale.sub i).log v)).div (2*I),v',?_⟩
  intro t
  rw [d.real,e.real]
  have a : 2 ≤ |t|+2 := by linarith [abs_nonneg t]
  have h := p a (by linarith : |t| ≤ |t|+2)
  exact phase_eq (pos_of_mul_pos_left (by linarith : 0 < F t * (|t|+2)^n) (by positivity))

end
end MandelbrotArea.AnalyticSum

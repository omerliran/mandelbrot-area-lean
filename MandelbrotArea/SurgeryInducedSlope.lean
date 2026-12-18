module

public import MandelbrotArea.SurgeryInducedPull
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
# The derivative of a normalized inverse branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

variable {P : Coordinates T}

namespace Pull
variable (branch : Pull P c x y n R g)
include branch

public theorem inj : InjOn g Renorm.disk := by
  intro z u w v e
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr branch.positive.ne')
  apply (P.bij y branch.target).bij.injOn (scaled branch.positive branch.small u) (scaled branch.positive branch.small v)
  rw [← branch.solves z u,← branch.solves w v,e]

public theorem slope :
    ‖mulAt c x n‖*P.rad x*‖deriv g 0‖ = P.rad y*R := by
  have b := Charts.center_mem
  have f := branch.maps b
  have v := scaled branch.positive branch.small b
  have d := (state c (P.chart x (g 0)) n).2.comp 0
    (((P.bij x branch.source).analytic _ f).differentiableAt.hasDerivAt.comp 0
      (branch.analytic 0 b).differentiableAt.hasDerivAt)
  have k := ((P.bij y branch.target).analytic _ v).differentiableAt.hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ))
  have u := d.unique (k.congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem b).mono branch.solves))
  rw [branch.center,P.center _ branch.source,mul_zero,mul_one] at u
  have e := congrArg norm u
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg branch.positive.le] at e
  rw [mul_assoc]
  exact e

end Pull
end Induced

end
end MandelbrotArea.Periods.Surgery

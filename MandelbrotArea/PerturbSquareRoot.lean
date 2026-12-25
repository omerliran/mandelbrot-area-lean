module

public import MandelbrotArea.PerturbSquareDivide
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ray.Analytic.Holomorphic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
/-!
# The transverse square coordinate on a fixed disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Folding
open Renorm Renorm.Recurrence Extremal Motion
open OrbitPatch
open Surgery.Perturb
open DiskIndex
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {φ ψ : ℂ → ℂ}

/-- The additive displacement of the critical value is unrestricted.
The new coordinate is uniform on the original open disk. -/
public lemma square (p : 0 < B) (q : 0 < ε) :
    ∃ δ > 0, ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 B) → deriv g 0 = 0 →
      (∀ z ∈ ball 0 B, ‖g z - z^2‖ ≤ δ) →
      ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball 0 B) ∧ L 0 = 0 ∧
        ∀ z ∈ ball 0 B, g z = g 0 + L z ^ 2 ∧ ‖L z - z‖ ≤ ε := by
  obtain ⟨h,η,l,d⟩ := root_at_one (div_pos q p)
  refine ⟨η * B^2 / 4,by positivity,?_⟩
  intro g a e c
  let f : ℂ → ℂ := fun z ↦ g z - z^2
  have i : AnalyticOnNhd ℂ f (ball 0 B) :=
    fun z m ↦ (a z m).fun_sub (analyticAt_id.fun_pow _)
  have j : deriv f 0 = 0 := by
    have u := ((a 0 (mem_ball_self p)).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' (0:ℂ)).pow 2)).deriv
    change deriv f 0 = _ at u
    simpa [e] using u
  obtain ⟨Q,u,v,w⟩ := divide p i j c
  have k (z) (m : z ∈ ball (0:ℂ) B) := d (Q z)
    ((w z m).trans_lt (by field_simp; linarith))
  refine ⟨fun z ↦ z*h (1+Q z),fun z m ↦ analyticAt_id.fun_mul
    ((k z m).1.comp_of_eq ((analyticAt_const (v:=(1:ℂ))).fun_add (u z m)) rfl),by simp,fun z m ↦ ?_⟩
  obtain ⟨_,r,t⟩ := k z m
  constructor
  · rw [mul_pow,r]
    have y := v z
    simp only [f,zero_pow (by decide : 2 ≠ 0),sub_zero] at y
    linear_combination -y
  rw [← mul_sub_one, norm_mul]
  exact (mul_le_mul (mem_ball_zero_iff.mp m).le t.le (norm_nonneg _) p.le).trans
    (le_of_eq (mul_div_cancel₀ _ p.ne'))

end Folding
end
end MandelbrotArea.Periods.Parapuzzle

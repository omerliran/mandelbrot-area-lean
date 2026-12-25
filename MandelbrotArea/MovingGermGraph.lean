module

public import MandelbrotArea.MovingGermTangent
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

/-!
# A joint derivative from one analytic moving graph
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace OrbitPatch
open Renorm Renorm.Recurrence Extremal Motion
open Renorm.Visits.Punctures
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {H : ℂ → ℂ ≃ₜ ℂ} {F G : ℂ → ℂ → ℂ} {Y : ℂ × ℂ → ℂ} {P : ℂ → ℂ}

/-- A differential criterion using one analytic graph through the point
instead of analytic dependence on all fixed spatial coordinates. -/
public theorem along
    (d : ∀ᶠ p : ℂ × ℂ in 𝓝 (a,x), ContinuousAt (uncurry F) p ∧
      AnalyticAt ℂ (F p.1) p.2)
    (v : DifferentiableAt ℂ f a) (z : f a = x)
    (u : DifferentiableAt ℂ (fun t ↦ F t (f t)) a) :
    DifferentiableAt ℂ (uncurry F) (a,x) := by
  let A := fun p : ℂ × ℂ ↦ F p.1 (f p.1)
  let D := deriv (F a) x
  let B := fun p : ℂ × ℂ ↦ p.2 - f p.1
  let G := fun p : ℂ × ℂ ↦ F p.1 p.2 - A p - D * B p
  have y : DifferentiableAt ℂ A (a,x) := u.comp (a,x) (f:=Prod.fst) differentiableAt_fst
  have b : DifferentiableAt ℂ B (a,x) := differentiableAt_snd.sub
    (v.comp (a,x) (f:=Prod.fst) differentiableAt_fst)
  have b₀ : B (a,x) = 0 := sub_eq_zero.mpr z.symm
  have g₀ : G (a,x) = 0 := by simp only [G,A,b₀,z,sub_self,mul_zero]
  have w : HasFDerivAt G (0 : (ℂ × ℂ) →L[ℂ] ℂ) (a,x) := by
    rw [hasFDerivAt_iff_isLittleO]
    have q := (remainder d v.continuousAt z)
    have r := b.hasFDerivAt.isBigO_sub
    simp only [b₀,sub_zero] at r
    simp only [zero_apply,g₀,sub_zero]
    exact q.trans_isBigO r
  have g := (w.differentiableAt.add (b.const_mul D)).add y
  exact g.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
    simp [G,uncurry,sub_add_cancel])

end OrbitPatch
end
end MandelbrotArea.Periods.Parapuzzle

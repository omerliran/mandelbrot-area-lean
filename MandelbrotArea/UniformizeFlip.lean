module

public import MandelbrotArea.UniformizeRiemann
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

/-!
# The involution in centered disk coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

/-- The nontrivial involution of a holomorphic two-to-one disk map is
the negative identity in a coordinate centered at its fixed point. -/
public lemma involution (d : AnalyticOnNhd ℂ f Renorm.disk)
    (m : MapsTo f Renorm.disk Renorm.disk) (z : f 0 = 0)
    (q : ∀ x ∈ Renorm.disk, f (f x) = x)
    (u : ∀ x ∈ Renorm.disk, f x = x → x = 0) :
    ∀ x ∈ Renorm.disk, f x = -x := by
  have k : f ∘ f =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with x i
    exact q x i
  have h := k.deriv_eq
  rw [deriv_comp _ (d _ (m Charts.center_mem)).differentiableAt
    (d _ Charts.center_mem).differentiableAt,z,deriv_id] at h
  have s : ‖dslope f 0 0‖ = (1:ℝ)/1 := by
    have j := congrArg norm h
    rw [norm_mul,norm_one] at j
    rw [dslope_same,div_one]
    nlinarith [norm_nonneg (deriv f 0)]
  have a := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div d.differentiableOn
    (show MapsTo f Renorm.disk (closedBall (f 0) 1) by
      rw [z];exact m.mono_right ball_subset_closedBall) Charts.center_mem s
  have b : (deriv f 0)^2 = (1:ℂ)^2 := by rw [sq,h,one_pow]
  intro x i
  have e := a i
  simp only [z,dslope_same,sub_zero,zero_add,smul_eq_mul] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with v|v
  · rw [v,mul_one] at e
    rw [u x i e,z,neg_zero]
  rw [e,v,mul_neg_one]

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle

module

public import MandelbrotArea.RadialSumPackingAttachment
public import MandelbrotArea.RadialSumAnnulusLift
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# The logarithmic multiplier disk for direct satellites
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

open NeutralCycle Arc
variable {U₀ V₀ : ↑components}

@[expose] public def constant := 512 * rate

public lemma constant_pos : 0 < constant := mul_pos (by norm_num) rate_pos

/-- A logarithmic multiplier disk inequality of Pommerenke, Levin and Yoccoz
type, with a nonoptimal absolute constant. Here k is the order of
the attaching root of unity, and G is a branch through the attachment. -/
public theorem multiplier_disk (d : Child U₀ V₀ w k) (t : Contact U₀ V₀ w k F) :
    ∃ G, AnalyticOnNhd ℂ G (ball 0 1) ∧ AnalyticAt ℂ G 1 ∧
      G 1 = Complex.log w ∧ (∀ z ∈ ball (0:ℂ) 1, Complex.exp (G z) = F z) ∧
      ∀ z ∈ ball (0:ℂ) 1,
        k*‖G z-Complex.log w‖^2 ≤ constant * period U₀ * Real.log ‖F z‖ := by
  have b : ‖F 1‖ = 1 := by rw [t.attachment,t.unit]
  obtain ⟨G,H,J,q,y,_⟩ := RadialSum.Affine.Quadratic.Reciprocal.analytic_log t.analytic
    (fun z a ↦ norm_pos_iff.mp (zero_lt_one.trans (t.outside z a))) t.regular
    (norm_pos_iff.mp (by rw [b]; exact one_pos))
  rw [t.attachment] at q
  have l : ∀ z ∈ ball (0:ℂ) 1, Complex.exp (G z) = F z := fun z a ↦ (y z a).symm
  refine ⟨G,H,J,q,l,fun z a ↦ ?_⟩
  obtain ⟨g,h,W,A,u⟩ := satellite_rays d t
  have j := rotation A u t.regular.continuousAt b
  rw [t.attachment] at j
  have v : k ≤ h := Nat.le_of_dvd u.pos (t.primitive.dvd_of_pow_eq_one h j)
  have p := edge A u t.regular.continuousAt b H.continuousOn J.continuousAt l a
  rw [q] at p
  apply le_trans (mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ h by exact_mod_cast v)
    (sq_nonneg _))
  apply p.trans
  unfold constant width
  push_cast
  exact le_of_eq (by ring)

end Packing

end
end MandelbrotArea.Periods.Renorm

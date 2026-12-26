module

public import MandelbrotArea.RayStripBasic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

/-!
# Comparing two lifts of a bypass endpoint
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {ε : ℝ}

/-- Two lifts over a preconnected set can differ only by a constant
sign if the second lift avoids the critical point. -/
public theorem pushed_sign {A : Type} [TopologicalSpace A] {D : Set A}
    (h : IsPreconnected D) {f g : A → ℂ} (u : ContinuousOn f D) (v : ContinuousOn g D)
    (e : ∀ y ∈ D, (P ∘ quad x) (f y) = (P ∘ quad x) (g y))
    (a : ∀ y ∈ D, g y ≠ 0) :
    EqOn f g D ∨ EqOn f (fun y => -g y) D := by
  refine h.eq_or_eq_neg_of_sq_eq u v ?_ (fun {y} hy => a y hy)
  intro y hy
  change f y ^ 2 = g y ^ 2
  exact add_right_cancel (P.injective (e y hy))

/-- Positive radii determine the continuous endpoint even at radius zero. -/
public theorem close_radius (p : 0 < ε)
    {f g : Icc (0:ℝ) ε → ℂ} (a : Continuous f) (b' : Continuous g)
    (e : ∀ r, 0 < r.val → f r = g r) : f = g := by
  have k : EqOn f g {r | 0 < r.val} := e
  funext r
  apply k.closure a b'
  apply closure_subtype.mpr
  have v : Ioc (0:ℝ) ε ⊆ Subtype.val '' {r : Icc (0:ℝ) ε | 0 < r.val} :=
    fun y hy => ⟨⟨y,hy.1.le,hy.2⟩,hy.1,rfl⟩
  apply closure_mono v
  rw [closure_Ioc p.ne]
  exact r.property

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows

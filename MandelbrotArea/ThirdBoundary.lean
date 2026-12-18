module

public import MandelbrotArea.ThirdCoefficients
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The circle is a natural boundary for both area functions

The normalized polynomial series is continuous on the closed disk
and analytic in its interior. There is no holomorphic continuation
through any point of the unit circle, including the point used for
the area evaluation.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel

open PolynomialGrid PositiveZeta Metric

variable {ι : Type} {q : MvPolynomial ι ℤ} {z : ℂ} {n : ℕ}

public structure Disk (q : MvPolynomial ι ℤ) : Prop where
  continuous : ContinuousOn (phi q) (closedBall 0 1)
  analytic : AnalyticOnNhd ℂ (phi q) (ball 0 1)
  boundary : ∀ ξ : ℂ, ‖ξ‖ = 1 → ¬Fabry.Through (phi q) ξ

namespace Lattice

variable (h : Lattice q)
include h

public lemma norm_le (x : ι → ℕ) (v : ‖z‖ ≤ 1) :
    ‖mono q z x‖ ≤ coefficient q x := by
  have t : (0:ℝ) < evalZ q x := by exact_mod_cast (show (0:ℤ) < evalZ q x from h.lower x)
  have y : 0 ≤ coefficient q x := one_div_nonneg.mpr t.le
  rw [mono,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg y]
  exact mul_le_of_le_one_left y (pow_le_one₀ (norm_nonneg _) v)

public theorem disk [Nonempty ι] : Disk q := by
  have d (x : ι → ℕ) : Differentiable ℂ (fun z ↦ mono q z x) :=
    (differentiable_id.pow _).mul_const _
  refine ⟨?_,?_,?_⟩
  · exact continuousOn_tsum (f := fun x z ↦ mono q z x)
      (fun i ↦ (d i).continuous.continuousOn) h.summable
      (fun i z m ↦ h.norm_le i (mem_closedBall_zero_iff.mp m))
  · exact (Complex.differentiableOn_tsum_of_summable_norm (F:=fun x z ↦ mono q z x)
      h.summable (fun i ↦ (d i).differentiableOn) isOpen_ball
      (fun i z m ↦ h.norm_le i (mem_ball_zero_iff.mp m).le)).analyticOnNhd isOpen_ball
  · rintro ξ w ⟨g,a,b⟩
    refine Fabry.natural_boundary h.absolute_coeff (discrete q) h.infinite ξ w ⟨g,a,?_⟩
    filter_upwards [b] with z y v using (y v).trans (h.equality v.le)

end Lattice

open Circuit (inside outside)

public theorem both_disks : Disk (polynomial inside) ∧ Disk (polynomial outside) :=
  ⟨Lattice.disk ⟨positive _ _,both.1⟩,Lattice.disk ⟨positive _ _,both.2⟩⟩

public theorem obstruction :
    ¬Fabry.Through (phi (polynomial inside)) root ∧
    ¬Fabry.Through (phi (polynomial outside)) root :=
  ⟨both_disks.1.boundary root root_norm,both_disks.2.boundary root root_norm⟩

end
end MandelbrotArea.CubicTwist

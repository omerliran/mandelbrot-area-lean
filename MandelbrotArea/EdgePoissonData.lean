module

public import MandelbrotArea.EdgePoissonBasic
import Mathlib.Tactic.Ring

/-!
# Affine barriers for continuous boundary data

On the sphere the barrier is squared distance from its base point.
Continuity bounds the oscillation nearby, and a single multiple of
the barrier covers the remaining compact part.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {b z : ℂ} {R ε : ℝ} {h₁ : ℂ → ℝ}

public theorem support_on (i : b ∈ sphere 0 R) (j : z ∈ sphere 0 R) :
    support R b z = dist z b ^ 2 := by
  rw [support,dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,mem_sphere_zero_iff_norm.mp i,
    mem_sphere_zero_iff_norm.mp j]
  ring

public theorem support_zero (i : b ∈ sphere 0 R) : support R b b = 0 := by
  rw [support_on i i,dist_self,zero_pow (by decide : 2 ≠ 0)]

public theorem support_bound (i : b ∈ sphere 0 R) (l : ContinuousOn h₁ (sphere 0 R))
    (p : 0 < ε) :
    ∃ A : ℝ, ∀ z ∈ sphere 0 R, |h₁ z - h₁ b| ≤ ε + A * support R b z := by
  obtain ⟨δ,q,near⟩ := Metric.continuousWithinAt_iff.mp (l b i) ε p
  have c : ContinuousOn (fun z => dist (h₁ z) (h₁ b)) (sphere 0 R) :=
    (continuous_id'.dist (continuous_const (y := h₁ b))).comp_continuousOn l
  obtain ⟨M,u⟩ := (isCompact_sphere 0 R).bddAbove_image c
  have m (z : ℂ) (j : z ∈ sphere 0 R) : dist (h₁ z) (h₁ b) ≤ M := u ⟨z,j,rfl⟩
  have pos := sq_pos_of_pos q
  have nonneg : 0 ≤ M / δ^2 := div_nonneg (dist_nonneg.trans (m b i)) pos.le
  refine ⟨M / δ^2,fun z j => ?_⟩
  rw [← Real.dist_eq,support_on i j]
  rcases lt_or_ge (dist z b) δ with a | a
  · exact (near j a).le.trans (le_add_of_nonneg_right (mul_nonneg nonneg (sq_nonneg _)))
  calc
    _ ≤ M := m z j
    _ = M / δ^2 * δ^2 := (div_mul_cancel₀ M pos.ne').symm
    _ ≤ M / δ^2 * dist z b ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.le a 2) nonneg
    _ ≤ _ := le_add_of_nonneg_left p.le

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface

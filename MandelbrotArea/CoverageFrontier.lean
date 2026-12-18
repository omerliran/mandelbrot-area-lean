module

public import MandelbrotArea.CoverageKernel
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
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage forces accumulation of centers at the boundary

Away from the boundary at most one component can have its center
in a sufficiently small ball. The remaining weights are summable.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


variable {c : ℂ} {r : ℝ}

public theorem recurrent (h : ¬ Summable (influence c)) (p : 0 < r) :
    ∃ᶠ U : ↑components in cofinite, dist c (central U).val < r := by
  intro e
  have f := measure_ne_top_of_subset all_subset Interior.finite_M
  have v : Summable (fun U : ↑components ↦ volume.real U.val) :=
    ENNReal.summable_toReal (component_sum.symm ▸ f : ∑' U : ↑components, volume U.val ≠ ⊤)
  apply h
  refine Summable.of_norm_bounded_eventually (v.div_const (r^2 * π)) ?_
  filter_upwards [e] with U g
  rw [Real.norm_eq_abs,abs_of_pos (positive c U),influence]
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le (le_of_not_gt g) 2) Real.pi_pos.le
  exact div_le_div_of_nonneg_left measureReal_nonneg (by positivity)
    (t.trans (le_add_of_nonneg_left measureReal_nonneg))

public theorem on_frontier (h : ¬ Summable (influence c)) : c ∈ frontier M := by
  have t (r : ℝ) (p : 0 < r) :
      ∃ᶠ U : ↑components in cofinite, (central U).val ∈ ball c r := by
    simpa only [mem_ball,dist_comm] using recurrent h p
  constructor
  · refine Metric.mem_closure_iff.mpr fun r p ↦ ?_
    obtain ⟨U,u⟩ := (t r p).exists
    exact ⟨_,all_subset (centers_subset (central U).property),by rwa [dist_comm]⟩
  · intro e
    obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp e)
    obtain ⟨U,u⟩ := (t r p).exists
    obtain ⟨V,v,k⟩ := ((t r p).and_eventually (eventually_cofinite_ne U)).exists
    have m := ReturnRatio.component_disk (central U) s ⟨_,u,center_mem _⟩
    have a := m v
    have b := center_mem (central V)
    rw [central_spec] at a b
    exact disjoint_left.mp (components_disjoint V.property U.property
      (fun e ↦ k (Subtype.ext e))) b a

public theorem ample_boundary (h : Ample c) : c ∈ frontier M :=
  on_frontier (divergence h)

public theorem all_ample_null : volume {c : ℂ | Ample c} = 0 := by
  refine measure_mono_null ?_ ample_null
  exact fun _ h ↦ ⟨(frontier_subset (ample_boundary h)).1,h⟩

end
end MandelbrotArea.Periods.Renorm.Landing

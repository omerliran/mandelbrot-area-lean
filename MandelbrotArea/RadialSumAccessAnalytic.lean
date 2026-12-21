module

public import MandelbrotArea.RadialSumAccessSample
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

/-!
# Analyticity and injectivity on the punctured external disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

open RiemannSphere OneDimension Parapuzzle
open scoped OnePoint RiemannSphere ContDiff

public theorem external_analytic {c w : ℂ} (h0 : 0 < ‖w‖)
    (hw : ‖w‖ < (superF 2).p c) :
    AnalyticAt ℂ (fun w' ↦ external c w') w := by
  have hm : ContMDiffAt I I ω (fun w' ↦ (superF 2).ray c w') w :=
    ((superF 2).ray_mAnalytic (mem_ext_of_norm_lt_p hw)).along_snd
  have hm' := (mAnalyticAt_iff_of_boundaryless (I := I) (J := I)).mp hm
  have hchart : extChartAt I ((superF 2).ray c w) = coePartialEquiv.symm := by
    rw [← external_coe_of_ext h0 hw]
    exact RiemannSphere.extChartAt_coe
  have hfun : (fun w' ↦ external c w') =
      (extChartAt I ((superF 2).ray c w) ∘ (fun w' ↦ (superF 2).ray c w') ∘
        (extChartAt I w).symm) := by
    ext w'
    simp only [Function.comp_apply, hchart, extChartAt_eq_refl, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, coePartialEquiv_symm_apply, external]
  rw [hfun]
  simpa [extChartAt_eq_refl] using hm'.2


public lemma slice_analytic (s : c ∈ M) :
    AnalyticOnNhd ℂ (external c) {w | 0 < ‖w‖ ∧ ‖w‖ < 1} :=
  fun _ a ↦ external_analytic a.1 (by rw [critical_height s]; exact a.2)

public lemma slice_inj (s : c ∈ M) :
    InjOn (external c) {w | 0 < ‖w‖ ∧ ‖w‖ < 1} :=
  (external_injOn_of_ext c).mono (by intro z a; exact  ⟨a.1,by rw [critical_height s]; exact a.2⟩)

public lemma slice_value (s : c ∈ M) (a : 0 < ‖w‖) (b : ‖w‖ < 1) :
    value c (external c w) = ‖w‖ :=
  external_value_of_ext a (by rw [critical_height s]; exact b)

end Access

end
end MandelbrotArea.Periods.Renorm

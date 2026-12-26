module

public import MandelbrotArea.StationaryCentral
public import MandelbrotArea.StationaryRegularSet
import MandelbrotArea.StationaryCentralZero
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A constant relative variation with zero initial slope

Clear the central pole before differentiating the relative equation.
Density of the regular set ensures that the cleared coefficient is a
nonzero germ. The local vanishing of the displacement then propagates
to the whole plane by analytic uniqueness.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma cleared_equation {q H w : ℂ → ℂ} {z c : ℂ} (ne : z ≠ 0)
    (same : H =ᶠ[𝓝 z] fun y ↦ y^2 * q y) (dq : DifferentiableAt ℂ q z) (nz : q z ≠ 0)
    (eq : (2 * deriv w z * q z + w z * deriv q z) / q z = c) :
    2 * deriv w z * H z + w z * deriv H z - 2 * (w z / z) * H z = c * H z := by
  have cancel : 2 * (w z / z) * (z^2 * q z) = 2 * w z * z * q z := by
    calc
      _ = 2 * (w z / z * z) * z * q z := by ring
      _ = _ := by rw [div_mul_cancel₀ _ ne]
  have d := ((hasDerivAt_pow 2 z).fun_mul dq.hasDerivAt).deriv
  rw [same.eq_of_nhds,same.deriv_eq,d,cancel]
  norm_num
  linear_combination z^2 * (div_eq_iff nz).mp eq

/-- An entire displacement vanishing to second order at the central mark
cannot have constant relative variation unless it is identically zero. -/
public theorem infinitesimal_zero {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ}
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖) {w : ℂ → ℂ} {c : ℂ}
    (aw : Differentiable ℂ w) (w0 : w 0 = 0) (wd : deriv w 0 = 0)
    (e : ∀ z ∈ {z : ℂ | z ∉ E A U ∧ q z ≠ 0},
      (2 * deriv w z * q z + w z * deriv q z) / q z = c) :
    c = 0 ∧ ∀ z, w z = 0 := by
  obtain ⟨H,ah,same⟩ := central t
  have hn : ¬ H =ᶠ[𝓝 (0:ℂ)] fun _ ↦ 0 := by
    intro flat
    have freq := mem_closure_iff_frequently.mp (regular_dense an peak 0)
    obtain ⟨z,⟨off,nz⟩,van,val⟩ :=
      (freq.and_eventually (flat.and (eventually_nhdsWithin_iff.mp same))).exists
    have ne : z ≠ 0 := fun h ↦ off (h.symm ▸ zero_mem_E A U)
    exact mul_ne_zero (pow_ne_zero 2 ne) nz ((val ne).symm.trans van)
  have eq : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      2 * deriv w z * H z + w z * deriv H z - 2 * (w z / z) * H z = c * H z := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos),
      ah.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn,
      eventually_eventually_nhdsWithin.mpr same] with z ne small nonzero localEq
    have off : z ∉ E A U := fun m ↦ (E_unit m ne).not_gt (mem_ball_zero_iff.mp small)
    rw [isOpen_compl_singleton.nhdsWithin_eq ne] at localEq
    have nz : q z ≠ 0 := fun h ↦ nonzero
      (localEq.self_of_nhds.trans (by rw [h,mul_zero]))
    exact cleared_equation ne localEq (an z off).differentiableAt nz (e z ⟨off,nz⟩)
  obtain ⟨zero,flat⟩ := central_zero ah (aw.analyticAt 0) hn w0 wd eq
  have entire : AnalyticOnNhd ℂ w univ := fun z _ ↦ aw.analyticAt z
  exact ⟨zero,fun z ↦ congrFun (entire.eq_of_eventuallyEq analyticOnNhd_const flat) z⟩

end MandelbrotArea.Periods.Stationary.Focus
